/-
  KeyRotation.Proofs

  Kernel-checked properties of `authorize` and the 2-of-2 `rotate`
  transition. No Mathlib, no incomplete proofs, no custom axioms.
-/
import KeyRotation.Model

namespace KeyRotation

/-! ## Signer membership -/

theorem signedBy_nil (key : KeyId) (scheme : Scheme) :
    signedBy [] key scheme = false :=
  rfl

theorem signedBy_cons (s : Signer) (ss : List Signer) (key : KeyId) (scheme : Scheme) :
    signedBy (s :: ss) key scheme =
      ((s.key == key && s.scheme == scheme) || signedBy ss key scheme) :=
  rfl

theorem signedBy_eq_true_iff (ss : List Signer) (key : KeyId) (scheme : Scheme) :
    signedBy ss key scheme = true ↔
      ∃ s ∈ ss, s.key = key ∧ s.scheme = scheme := by
  induction ss with
  | nil =>
    simp [signedBy]
  | cons s ss ih =>
    simp only [signedBy, List.any_cons]
    rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    simp only [signedBy] at ih
    rw [ih]
    constructor
    · intro h
      cases h with
      | inl hp =>
        exact ⟨s, List.Mem.head _, hp⟩
      | inr hrest =>
        obtain ⟨t, ht, hp⟩ := hrest
        exact ⟨t, List.Mem.tail _ ht, hp⟩
    · intro h
      obtain ⟨t, ht, hp⟩ := h
      cases ht with
      | head =>
        exact Or.inl hp
      | tail _ hmem =>
        exact Or.inr ⟨t, hmem, hp⟩

theorem signedBy_false_of_forall_ne (ss : List Signer) (key : KeyId) (scheme : Scheme)
    (h : ∀ s ∈ ss, s.key ≠ key ∨ s.scheme ≠ scheme) :
    signedBy ss key scheme = false := by
  cases hb : signedBy ss key scheme with
  | false => rfl
  | true =>
    obtain ⟨s, hs, hk, hsch⟩ := (signedBy_eq_true_iff ss key scheme).1 hb
    cases h s hs with
    | inl hne => exact (hne hk).elim
    | inr hne => exact (hne hsch).elim

/-! ## authorize -/

theorem authorize_iff (acc : Account) (signers : List Signer) :
    authorize acc signers = true ↔
      signedBy signers acc.currentKey acc.scheme = true :=
  Iff.rfl

theorem authorize_false_of_missing (acc : Account) (signers : List Signer)
    (h : signedBy signers acc.currentKey acc.scheme = false) :
    authorize acc signers = false :=
  h

/-! ## rotate precondition -/

theorem rotatePre_iff (acc : Account) (ix : RotateIx) :
    rotatePre acc ix = true ↔
      ix.expectedNonce = acc.rotationNonce ∧
      ix.nextKey ≠ acc.currentKey ∧
      signedBy ix.signers acc.currentKey acc.scheme = true ∧
      signedBy ix.signers ix.nextKey ix.nextScheme = true := by
  simp [rotatePre, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc]

/-- `rotate` succeeds if and only if the nonce matches, the next key is
    distinct, and both the current key (under the current scheme) and the
    next key (under the next scheme) signed. -/
theorem rotate_succeeds_iff (acc : Account) (ix : RotateIx) :
    rotatePre acc ix = true ↔
      ix.expectedNonce = acc.rotationNonce ∧
      ix.nextKey ≠ acc.currentKey ∧
      signedBy ix.signers acc.currentKey acc.scheme = true ∧
      signedBy ix.signers ix.nextKey ix.nextScheme = true :=
  rotatePre_iff acc ix

/-! ## Success and failure effects -/

theorem rotate_preserves_address (acc : Account) (ix : RotateIx) :
    (rotate acc ix).address = acc.address := by
  unfold rotate
  split <;> rfl

theorem rotate_success_fields (acc : Account) (ix : RotateIx)
    (h : rotatePre acc ix = true) :
    (rotate acc ix).address = acc.address ∧
    (rotate acc ix).currentKey = ix.nextKey ∧
    (rotate acc ix).scheme = ix.nextScheme ∧
    (rotate acc ix).rotationNonce = acc.rotationNonce + 1 := by
  simp [rotate, h]

theorem rotate_failure_unchanged (acc : Account) (ix : RotateIx)
    (h : rotatePre acc ix = false) :
    rotate acc ix = acc := by
  simp [rotate, h]

theorem rotate_changes_iff_success (acc : Account) (ix : RotateIx) :
    rotate acc ix ≠ acc ↔ rotatePre acc ix = true := by
  cases hp : rotatePre acc ix with
  | false =>
    simp [rotate_failure_unchanged acc ix hp]
  | true =>
    have hf := rotate_success_fields acc ix hp
    constructor
    · intro _; rfl
    · intro _
      intro heq
      have : (rotate acc ix).rotationNonce = acc.rotationNonce := by rw [heq]
      rw [hf.2.2.2] at this
      exact Nat.succ_ne_self acc.rotationNonce this

/-! ## Post-rotation invalidation -/

theorem rotate_success_replaces_key (acc : Account) (ix : RotateIx)
    (h : rotatePre acc ix = true) :
    (rotate acc ix).currentKey ≠ acc.currentKey := by
  have hf := rotate_success_fields acc ix h
  have hne := ((rotatePre_iff acc ix).1 h).2.1
  rw [hf.2.1]
  exact hne

theorem old_key_cannot_authorize_after_rotation (acc : Account) (ix : RotateIx)
    (h : rotatePre acc ix = true) :
    authorize (rotate acc ix)
      [{ key := acc.currentKey, scheme := acc.scheme }] = false := by
  have hne := rotate_success_replaces_key acc ix h
  have hf := rotate_success_fields acc ix h
  simp [authorize, signedBy, hf.2.1]
  intro heq
  exact (hne (hf.2.1.trans heq.symm)).elim

theorem missing_current_key_cannot_authorize (acc : Account) (signers : List Signer)
    (h : signedBy signers acc.currentKey acc.scheme = false) :
    authorize acc signers = false :=
  h

theorem old_key_cannot_initiate_rotation_after_rotation
    (acc : Account) (ix ix2 : RotateIx)
    (_h : rotatePre acc ix = true)
    (hmiss : signedBy ix2.signers (rotate acc ix).currentKey (rotate acc ix).scheme = false) :
    rotatePre (rotate acc ix) ix2 = false := by
  cases hp : rotatePre (rotate acc ix) ix2 with
  | false => rfl
  | true =>
    have hcur := ((rotatePre_iff (rotate acc ix) ix2).1 hp).2.2.1
    rw [hmiss] at hcur
    cases hcur

/-! ## No unilateral rotation -/

theorem current_key_alone_cannot_rotate (acc : Account) (ix : RotateIx)
    (honly : ∀ s ∈ ix.signers, s.key = acc.currentKey ∧ s.scheme = acc.scheme) :
    rotatePre acc ix = false := by
  cases hp : rotatePre acc ix with
  | false => rfl
  | true =>
    have hpre := (rotatePre_iff acc ix).1 hp
    have hne : ix.nextKey ≠ acc.currentKey := hpre.2.1
    have hnext : signedBy ix.signers ix.nextKey ix.nextScheme = true := hpre.2.2.2
    have hall : ∀ s ∈ ix.signers, s.key ≠ ix.nextKey ∨ s.scheme ≠ ix.nextScheme := by
      intro s hs
      have hs' := honly s hs
      by_cases hsch : s.scheme = ix.nextScheme
      · left
        intro hk
        exact hne (hk.symm.trans hs'.1)
      · exact Or.inr hsch
    have := signedBy_false_of_forall_ne ix.signers ix.nextKey ix.nextScheme hall
    rw [this] at hnext
    cases hnext

theorem next_key_alone_cannot_rotate (acc : Account) (ix : RotateIx)
    (honly : ∀ s ∈ ix.signers, s.key = ix.nextKey ∧ s.scheme = ix.nextScheme) :
    rotatePre acc ix = false := by
  cases hp : rotatePre acc ix with
  | false => rfl
  | true =>
    have hpre := (rotatePre_iff acc ix).1 hp
    have hne : ix.nextKey ≠ acc.currentKey := hpre.2.1
    have hcur : signedBy ix.signers acc.currentKey acc.scheme = true := hpre.2.2.1
    have hall : ∀ s ∈ ix.signers, s.key ≠ acc.currentKey ∨ s.scheme ≠ acc.scheme := by
      intro s hs
      have hs' := honly s hs
      by_cases hsch : s.scheme = acc.scheme
      · left
        intro hk
        exact hne (hs'.1.symm.trans hk)
      · exact Or.inr hsch
    have := signedBy_false_of_forall_ne ix.signers acc.currentKey acc.scheme hall
    rw [this] at hcur
    cases hcur

/-! ## Replay protection -/

theorem replay_of_succeeded_rotation_fails (acc : Account) (ix : RotateIx)
    (h : rotatePre acc ix = true) :
    rotatePre (rotate acc ix) ix = false := by
  have hf := rotate_success_fields acc ix h
  have hnonce := ((rotatePre_iff acc ix).1 h).1
  cases hp : rotatePre (rotate acc ix) ix with
  | false => rfl
  | true =>
    have hpre := (rotatePre_iff (rotate acc ix) ix).1 hp
    have : ix.expectedNonce = acc.rotationNonce + 1 := by
      rw [← hf.2.2.2]
      exact hpre.1
    rw [hnonce] at this
    exact (Nat.succ_ne_self acc.rotationNonce this.symm).elim

theorem stale_nonce_fails (acc : Account) (ix : RotateIx)
    (h : ix.expectedNonce ≠ acc.rotationNonce) :
    rotatePre acc ix = false := by
  cases hp : rotatePre acc ix with
  | false => rfl
  | true =>
    exact (h ((rotatePre_iff acc ix).1 hp).1).elim

/-! ## Multi-step preservation -/

theorem applyRotations_preserves_address (acc : Account) (ixs : List RotateIx) :
    (applyRotations acc ixs).address = acc.address := by
  induction ixs generalizing acc with
  | nil => rfl
  | cons ix rest ih =>
    simp [applyRotations]
    rw [ih, rotate_preserves_address]

theorem applyRotations_nonce_eq_initial_plus_successes
    (acc : Account) (ixs : List RotateIx) :
    (applyRotations acc ixs).rotationNonce =
      acc.rotationNonce + successCount acc ixs := by
  induction ixs generalizing acc with
  | nil =>
    simp [applyRotations, successCount]
  | cons ix rest ih =>
    cases hp : rotatePre acc ix with
    | false =>
      have hstay := rotate_failure_unchanged acc ix hp
      simp [applyRotations, successCount, hp, hstay]
      exact ih acc
    | true =>
      have hf := rotate_success_fields acc ix hp
      simp [applyRotations, successCount, hp]
      rw [ih, hf.2.2.2]
      omega

theorem applyRotations_address_and_nonce (acc : Account) (ixs : List RotateIx) :
    (applyRotations acc ixs).address = acc.address ∧
    (applyRotations acc ixs).rotationNonce =
      acc.rotationNonce + successCount acc ixs :=
  ⟨applyRotations_preserves_address acc ixs,
    applyRotations_nonce_eq_initial_plus_successes acc ixs⟩

end KeyRotation
