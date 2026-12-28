/-
  KeyRotation.Model

  Executable model of a program-owned account that stores a rotatable
  authority key, plus the 2-of-2 atomic `rotate` transition and the
  `authorize` check used by ordinary account actions.

  Cryptographic verification is not modelled. A signer entry is treated as
  a claim that the named key, under the named scheme, signed the
  transaction. Presence of that pair is the model's stand-in for a valid
  signature.

  Rotation nonce is a `Nat`. Increment never overflows. Self-rotation
  (`nextKey = currentKey`) is rejected, including a scheme-only change that
  reuses the same key identifier.
-/

namespace KeyRotation

/-- SIMD-0759 typed signer schemes used by TxV2. -/
inductive Scheme where
  | ed25519
  | mldsa44
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

def Scheme.name : Scheme → String
  | .ed25519 => "Ed25519"
  | .mldsa44 => "ML-DSA-44"

/-- Key identifier. Address derivation from key bytes is out of scope. -/
abbrev KeyId := Nat

/-- A claimed signature: this key, under this scheme, signed the transaction. -/
structure Signer where
  key : KeyId
  scheme : Scheme
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

/-- Program-owned account at a fixed address. -/
structure Account where
  /-- Immutable account identity. Rotation never writes this field. -/
  address : Nat
  currentKey : KeyId
  scheme : Scheme
  /-- Strictly monotonic rotation counter. -/
  rotationNonce : Nat
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

/-- 2-of-2 rotation instruction. -/
structure RotateIx where
  nextKey : KeyId
  nextScheme : Scheme
  expectedNonce : Nat
  signers : List Signer
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

/-- True iff `signers` contains `key` under `scheme`. -/
def signedBy (signers : List Signer) (key : KeyId) (scheme : Scheme) : Bool :=
  signers.any fun s => s.key == key && s.scheme == scheme

/-- Ordinary account action. Succeeds iff the current key signed under the
    current scheme. -/
def authorize (acc : Account) (signers : List Signer) : Bool :=
  signedBy signers acc.currentKey acc.scheme

/-- Rotation succeeds iff all four checks hold:
    1. `expectedNonce` equals the account nonce
    2. `nextKey` differs from `currentKey` (self-rotation is rejected)
    3. `currentKey` signed under `account.scheme`
    4. `nextKey` signed under `nextScheme` -/
def rotatePre (acc : Account) (ix : RotateIx) : Bool :=
  (ix.expectedNonce == acc.rotationNonce) &&
  (ix.nextKey != acc.currentKey) &&
  signedBy ix.signers acc.currentKey acc.scheme &&
  signedBy ix.signers ix.nextKey ix.nextScheme

/-- Apply a rotation. On failure the account is returned unchanged. -/
def rotate (acc : Account) (ix : RotateIx) : Account :=
  if rotatePre acc ix then
    { address := acc.address
      currentKey := ix.nextKey
      scheme := ix.nextScheme
      rotationNonce := acc.rotationNonce + 1 }
  else
    acc

/-- Fold `rotate` over a sequence of instructions. Failed steps leave the
    account unchanged and the fold continues. -/
def applyRotations (acc : Account) : List RotateIx → Account
  | [] => acc
  | ix :: rest => applyRotations (rotate acc ix) rest

/-- Number of successful rotations in a sequence, counted against the
    evolving account state. -/
def successCount (acc : Account) : List RotateIx → Nat
  | [] => 0
  | ix :: rest =>
      (if rotatePre acc ix then 1 else 0) + successCount (rotate acc ix) rest

end KeyRotation
