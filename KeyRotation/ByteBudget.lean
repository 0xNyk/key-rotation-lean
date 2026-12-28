/-
  KeyRotation.ByteBudget

  TxV2 byte-budget bridge for 2-of-2 rotation transactions.

  Framing convention, identical to `0xNyk/txv2-lean`:
  * typed Ed25519 signature = 65 bytes
  * typed ML-DSA-44 signature = 3,734 bytes
  * v2 serialized size = message length + sum of typed signature lengths
    (`txSize_eq` / `v2_all_mldsa_size_eq` in txv2-lean). Signatures are
    appended after the message; there is no extra framing beyond the
    message itself.
  * therefore remaining message room is `limit - signatureBytes`
  * two ML-DSA-44 signatures occupy 7,468 bytes, leaving 724 bytes of
    message at 8,192 and 4,820 bytes at 12,288
    (`two_mldsa44_fits_8192_iff`, `two_mldsa44_fits_12288_iff`)
  * three ML-DSA-44 signatures occupy 11,202 bytes: impossible at 8,192,
    leaving 1,086 bytes of message at 12,288
-/
import KeyRotation.Model

namespace KeyRotation
namespace ByteBudget

/-! ## Primary-source constants (SIMD-0759 / SIMD-0791, matching txv2-lean) -/

/-- SIMD-0759 typed Ed25519 signature: 1 + 64 = 65. -/
def ed25519TypedLen : Nat := 65
/-- SIMD-0759 typed ML-DSA-44 signature: 1 + 1 + 1,312 + 2,420 = 3,734. -/
def mldsa44TypedLen : Nat := 3734
/-- SIMD-0742 / SIMD-0791 feature inactive: shared v1/v2 limit. -/
def limitShared8192 : Nat := 8192
/-- SIMD-0791 feature active: shared v1/v2 limit. -/
def limitShared12288 : Nat := 12288

def typedLen : Scheme → Nat
  | .ed25519 => ed25519TypedLen
  | .mldsa44 => mldsa44TypedLen

theorem ed25519_typed_len : ed25519TypedLen = 65 := rfl
theorem mldsa44_typed_len : mldsa44TypedLen = 3734 := rfl
theorem typedLen_ed25519 : typedLen .ed25519 = 65 := rfl
theorem typedLen_mldsa44 : typedLen .mldsa44 = 3734 := rfl

/-- Serialized v2 size under the txv2-lean convention. -/
def txSize (messageLen sigBytes : Nat) : Nat := messageLen + sigBytes

def fits (limit messageLen sigBytes : Nat) : Bool :=
  txSize messageLen sigBytes ≤ limit

/-! ## 2-signer rotation pairs -/

def twoSignerSigBytes (current next : Scheme) : Nat :=
  typedLen current + typedLen next

theorem two_ed25519_sig_bytes :
    twoSignerSigBytes .ed25519 .ed25519 = 130 := by decide

theorem ed25519_to_mldsa44_sig_bytes :
    twoSignerSigBytes .ed25519 .mldsa44 = 3799 := by decide

theorem mldsa44_to_ed25519_sig_bytes :
    twoSignerSigBytes .mldsa44 .ed25519 = 3799 := by decide

theorem two_mldsa44_sig_bytes :
    twoSignerSigBytes .mldsa44 .mldsa44 = 7468 := by decide

/-- Same arithmetic as txv2-lean `two_mldsa44_signature_bytes`. -/
theorem two_mldsa44_signature_bytes : 2 * mldsa44TypedLen = 7468 := by decide

theorem two_mldsa44_message_room_8192 : limitShared8192 - 7468 = 724 := by decide
theorem two_mldsa44_message_room_12288 : limitShared12288 - 7468 = 4820 := by decide

/-- Largest message that fits beside `sigBytes` under `limit`. -/
def maxMessage (limit sigBytes : Nat) : Nat := limit - sigBytes

theorem max_message_ed25519_ed25519_8192 :
    maxMessage limitShared8192 130 = 8062 := by decide
theorem max_message_ed25519_ed25519_12288 :
    maxMessage limitShared12288 130 = 12158 := by decide
theorem max_message_mixed_8192 :
    maxMessage limitShared8192 3799 = 4393 := by decide
theorem max_message_mixed_12288 :
    maxMessage limitShared12288 3799 = 8489 := by decide
theorem max_message_two_mldsa44_8192 :
    maxMessage limitShared8192 7468 = 724 := by decide
theorem max_message_two_mldsa44_12288 :
    maxMessage limitShared12288 7468 = 4820 := by decide

/-! ### Exact iff bounds: Ed25519 → Ed25519 (130 B typed signatures) -/

theorem ed25519_ed25519_fits_8192_iff (messageLen : Nat) :
    txSize messageLen 130 ≤ 8192 ↔ messageLen ≤ 8062 := by
  unfold txSize
  omega

theorem ed25519_ed25519_fits_12288_iff (messageLen : Nat) :
    txSize messageLen 130 ≤ 12288 ↔ messageLen ≤ 12158 := by
  unfold txSize
  omega

/-! ### Exact iff bounds: Ed25519 → ML-DSA-44 and reverse (3,799 B) -/

theorem mixed_fits_8192_iff (messageLen : Nat) :
    txSize messageLen 3799 ≤ 8192 ↔ messageLen ≤ 4393 := by
  unfold txSize
  omega

theorem mixed_fits_12288_iff (messageLen : Nat) :
    txSize messageLen 3799 ≤ 12288 ↔ messageLen ≤ 8489 := by
  unfold txSize
  omega

theorem ed25519_to_mldsa44_fits_8192_iff (messageLen : Nat) :
    txSize messageLen (twoSignerSigBytes .ed25519 .mldsa44) ≤ 8192 ↔
      messageLen ≤ 4393 := by
  rw [ed25519_to_mldsa44_sig_bytes]
  exact mixed_fits_8192_iff messageLen

theorem ed25519_to_mldsa44_fits_12288_iff (messageLen : Nat) :
    txSize messageLen (twoSignerSigBytes .ed25519 .mldsa44) ≤ 12288 ↔
      messageLen ≤ 8489 := by
  rw [ed25519_to_mldsa44_sig_bytes]
  exact mixed_fits_12288_iff messageLen

theorem mldsa44_to_ed25519_fits_8192_iff (messageLen : Nat) :
    txSize messageLen (twoSignerSigBytes .mldsa44 .ed25519) ≤ 8192 ↔
      messageLen ≤ 4393 := by
  rw [mldsa44_to_ed25519_sig_bytes]
  exact mixed_fits_8192_iff messageLen

theorem mldsa44_to_ed25519_fits_12288_iff (messageLen : Nat) :
    txSize messageLen (twoSignerSigBytes .mldsa44 .ed25519) ≤ 12288 ↔
      messageLen ≤ 8489 := by
  rw [mldsa44_to_ed25519_sig_bytes]
  exact mixed_fits_12288_iff messageLen

/-! ### Exact iff bounds: ML-DSA-44 → ML-DSA-44 (7,468 B)

These match txv2-lean `two_mldsa44_fits_8192_iff` (message ≤ 724) and
`two_mldsa44_fits_12288_iff` (message ≤ 4,820). -/

theorem two_mldsa44_fits_8192_iff (messageLen : Nat) :
    txSize messageLen 7468 ≤ 8192 ↔ messageLen ≤ 724 := by
  unfold txSize
  omega

theorem two_mldsa44_fits_12288_iff (messageLen : Nat) :
    txSize messageLen 7468 ≤ 12288 ↔ messageLen ≤ 4820 := by
  unfold txSize
  omega

theorem mldsa44_mldsa44_fits_8192_iff (messageLen : Nat) :
    txSize messageLen (twoSignerSigBytes .mldsa44 .mldsa44) ≤ 8192 ↔
      messageLen ≤ 724 := by
  rw [two_mldsa44_sig_bytes]
  exact two_mldsa44_fits_8192_iff messageLen

theorem mldsa44_mldsa44_fits_12288_iff (messageLen : Nat) :
    txSize messageLen (twoSignerSigBytes .mldsa44 .mldsa44) ≤ 12288 ↔
      messageLen ≤ 4820 := by
  rw [two_mldsa44_sig_bytes]
  exact two_mldsa44_fits_12288_iff messageLen

/-! ## Separate third fee-payer signer -/

def threeSignerSigBytes (fee current next : Scheme) : Nat :=
  typedLen fee + typedLen current + typedLen next

theorem three_ed25519_sig_bytes :
    threeSignerSigBytes .ed25519 .ed25519 .ed25519 = 195 := by decide

theorem ed25519_fee_ed25519_mldsa44_sig_bytes :
    threeSignerSigBytes .ed25519 .ed25519 .mldsa44 = 3864 := by decide

theorem ed25519_fee_two_mldsa44_sig_bytes :
    threeSignerSigBytes .ed25519 .mldsa44 .mldsa44 = 7533 := by decide

theorem mldsa44_fee_two_ed25519_sig_bytes :
    threeSignerSigBytes .mldsa44 .ed25519 .ed25519 = 3864 := by decide

theorem mldsa44_fee_mixed_sig_bytes :
    threeSignerSigBytes .mldsa44 .ed25519 .mldsa44 = 7533 := by decide

/-- Same arithmetic as txv2-lean `three_mldsa44_signature_bytes`. -/
theorem three_mldsa44_signature_bytes : 3 * mldsa44TypedLen = 11202 := by decide

theorem three_mldsa44_sig_bytes :
    threeSignerSigBytes .mldsa44 .mldsa44 .mldsa44 = 11202 := by decide

theorem three_mldsa44_exceeds_8192 : 8192 < 11202 := by decide

theorem three_mldsa44_message_room_12288 : limitShared12288 - 11202 = 1086 := by decide

theorem three_ed25519_fits_8192_iff (messageLen : Nat) :
    txSize messageLen 195 ≤ 8192 ↔ messageLen ≤ 7997 := by
  unfold txSize; omega

theorem three_ed25519_fits_12288_iff (messageLen : Nat) :
    txSize messageLen 195 ≤ 12288 ↔ messageLen ≤ 12093 := by
  unfold txSize; omega

theorem fee_ed25519_mixed_fits_8192_iff (messageLen : Nat) :
    txSize messageLen 3864 ≤ 8192 ↔ messageLen ≤ 4328 := by
  unfold txSize; omega

theorem fee_ed25519_mixed_fits_12288_iff (messageLen : Nat) :
    txSize messageLen 3864 ≤ 12288 ↔ messageLen ≤ 8424 := by
  unfold txSize; omega

theorem fee_ed25519_two_mldsa44_fits_8192_iff (messageLen : Nat) :
    txSize messageLen 7533 ≤ 8192 ↔ messageLen ≤ 659 := by
  unfold txSize; omega

theorem fee_ed25519_two_mldsa44_fits_12288_iff (messageLen : Nat) :
    txSize messageLen 7533 ≤ 12288 ↔ messageLen ≤ 4755 := by
  unfold txSize; omega

theorem fee_mldsa44_two_ed25519_fits_8192_iff (messageLen : Nat) :
    txSize messageLen 3864 ≤ 8192 ↔ messageLen ≤ 4328 :=
  fee_ed25519_mixed_fits_8192_iff messageLen

theorem fee_mldsa44_two_ed25519_fits_12288_iff (messageLen : Nat) :
    txSize messageLen 3864 ≤ 12288 ↔ messageLen ≤ 8424 :=
  fee_ed25519_mixed_fits_12288_iff messageLen

theorem fee_mldsa44_mixed_fits_8192_iff (messageLen : Nat) :
    txSize messageLen 7533 ≤ 8192 ↔ messageLen ≤ 659 :=
  fee_ed25519_two_mldsa44_fits_8192_iff messageLen

theorem fee_mldsa44_mixed_fits_12288_iff (messageLen : Nat) :
    txSize messageLen 7533 ≤ 12288 ↔ messageLen ≤ 4755 :=
  fee_ed25519_two_mldsa44_fits_12288_iff messageLen

/-- Three ML-DSA-44 typed signatures (11,202 B) cannot fit in 8,192 B,
    regardless of message length. -/
theorem three_mldsa44_impossible_8192 (messageLen : Nat) :
    ¬ txSize messageLen 11202 ≤ 8192 := by
  unfold txSize
  omega

/-- Three ML-DSA-44 signers at 12,288 B fit iff the message is at most 1,086 B. -/
theorem three_mldsa44_fits_12288_iff (messageLen : Nat) :
    txSize messageLen 11202 ≤ 12288 ↔ messageLen ≤ 1086 := by
  unfold txSize
  omega

theorem fee_mldsa44_two_mldsa44_impossible_8192 (messageLen : Nat) :
    ¬ txSize messageLen (threeSignerSigBytes .mldsa44 .mldsa44 .mldsa44) ≤ 8192 := by
  rw [three_mldsa44_sig_bytes]
  exact three_mldsa44_impossible_8192 messageLen

theorem fee_mldsa44_two_mldsa44_fits_12288_iff (messageLen : Nat) :
    txSize messageLen (threeSignerSigBytes .mldsa44 .mldsa44 .mldsa44) ≤ 12288 ↔
      messageLen ≤ 1086 := by
  rw [three_mldsa44_sig_bytes]
  exact three_mldsa44_fits_12288_iff messageLen

end ByteBudget
end KeyRotation
