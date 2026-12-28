# key-rotation-lean

Lean 4 model of Solana 2-of-2 atomic key rotation and post-quantum account migration. The Lean kernel checks the rotation state machine (Ed25519 → Ed25519, Ed25519 → ML-DSA-44, ML-DSA-44 → ML-DSA-44) and the TxV2 byte-budget bounds for those signer pairs. Signature wire sizes and the size = message + typed-signatures convention are the same constants proved in [0xNyk/txv2-lean](https://github.com/0xNyk/txv2-lean) for [SIMD-0759](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0759-typed-transaction-signers.md) and [SIMD-0791](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0791-increase-txv1-and-txv2-size-limit.md).

A deterministic generator emits 38 conformance vectors.

## Verification receipt

| Check | Result |
| --- | --- |
| Toolchain | Lean 4.36.0, pinned in `lean-toolchain`. No Mathlib, no dependencies |
| `lake build` | succeeds, 0 warnings |
| Theorems | 75: 23 in `Proofs.lean`, 52 in `ByteBudget.lean` |
| Incomplete proofs | 0 |
| `#print axioms` (`Audit.lean`, covers all 75) | 33 depend on no axioms; 3 on `propext`; 4 on `propext`, `Quot.sound`; 35 on `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx`, no custom axioms |
| Conformance vectors | 38 in `vectors/conformance.json`, all match their expected outcome; reruns are byte-identical |

Reproduce:

```bash
lake build                      # 0 warnings
lake exe key-rotation-vectors   # writes vectors/conformance.json; fails if any vector misses its expected outcome
lake env lean Audit.lean        # #print axioms for all 75 theorems
```

| Area | What is proved | Key theorems |
| --- | --- | --- |
| Rotation precondition | `rotate` succeeds iff the expected nonce matches, `nextKey ≠ currentKey`, and both the current key (under the current scheme) and the next key (under the next scheme) signed | `rotate_succeeds_iff` |
| Success | Address is preserved; `currentKey` becomes `nextKey`; `scheme` becomes `nextScheme`; nonce increments by 1 | `rotate_success_fields` |
| Failure | The account is bit-for-bit unchanged | `rotate_failure_unchanged` |
| Invalidation | After a successful rotation the old key cannot authorize, and a rotation that lacks the new current-key signature fails | `old_key_cannot_authorize_after_rotation`, `old_key_cannot_initiate_rotation_after_rotation` |
| 2-of-2 | Neither the current key alone nor the next key alone can rotate | `current_key_alone_cannot_rotate`, `next_key_alone_cannot_rotate` |
| Replay | Replaying a succeeded rotation against the incremented nonce fails | `replay_of_succeeded_rotation_fails` |
| Sequences | Across any sequence of rotations, address never changes and nonce equals initial nonce plus the number of successes | `applyRotations_address_and_nonce` |
| TxV2 budget | Two ML-DSA-44 typed signatures occupy 7,468 B, leaving a 724 B message at 8,192 B and a 4,820 B message at 12,288 B | `two_mldsa44_fits_8192_iff`, `two_mldsa44_fits_12288_iff` |

Self-rotation (`nextKey = currentKey`) is rejected, including a scheme-only change that reuses the same key identifier. The rotation nonce is a `Nat`, so increment does not overflow.

Mainnet measurements behind the TxV2 / ML-DSA-44 work: [solpq.xyz](https://solpq.xyz). Sibling wire-format proofs: [0xNyk/txv2-lean](https://github.com/0xNyk/txv2-lean).

## Byte-budget summary

Framing matches txv2-lean: v2 serialized size = message length + sum of typed signature lengths. Typed Ed25519 = 65 B. Typed ML-DSA-44 = 3,734 B. Remaining message room is `limit − signatureBytes`.

| Signers | Typed signature bytes | Max message at 8,192 B | Max message at 12,288 B |
| --- | ---: | ---: | ---: |
| Ed25519 → Ed25519 | 130 | 8,062 | 12,158 |
| Ed25519 → ML-DSA-44 (and reverse) | 3,799 | 4,393 | 8,489 |
| ML-DSA-44 → ML-DSA-44 | 7,468 | 724 | 4,820 |
| Ed25519 fee payer + Ed25519 + Ed25519 | 195 | 7,997 | 12,093 |
| Ed25519 fee payer + mixed pair | 3,864 | 4,328 | 8,424 |
| Ed25519 fee payer + two ML-DSA-44 | 7,533 | 659 | 4,755 |
| ML-DSA-44 fee payer + two Ed25519 | 3,864 | 4,328 | 8,424 |
| ML-DSA-44 fee payer + mixed pair | 7,533 | 659 | 4,755 |
| Three ML-DSA-44 (fee payer + rotation pair) | 11,202 | impossible | 1,086 |

The live PQ migration path is the mixed 3,799 B pair: both limits leave thousands of bytes of message room. Two ML-DSA-44 rotation signatures already consume 7,468 B. A third ML-DSA-44 fee-payer signature pushes the signature section to 11,202 B, which cannot fit in 8,192 B and leaves 1,086 B of message at 12,288 B.

## Model

A program-owned account stores:

- `address` — immutable account identity
- `currentKey` — key identifier
- `scheme` — `Ed25519` or `ML-DSA-44`
- `rotationNonce` — strictly monotonic `Nat`

`authorize acc signers` succeeds iff `currentKey` signed under `acc.scheme`.

`rotate acc ix` takes `(nextKey, nextScheme, expectedNonce, signers)`. On success it writes the new key, scheme, and nonce. On failure it returns `acc` unchanged.

A signer entry is a claim that the named key, under the named scheme, signed the transaction. Presence of that pair is the model's stand-in for a valid signature.

## Files

- `KeyRotation/Model.lean`: account, `authorize`, `rotate`, sequence fold
- `KeyRotation/Proofs.lean`: state-machine theorems
- `KeyRotation/ByteBudget.lean`: SIMD-0759 / SIMD-0791 size bounds for rotation signer sets
- `KeyRotation/Vectors.lean`, `Main.lean`: vector generator behind `lake exe key-rotation-vectors`
- `Audit.lean`: `#print axioms` for every theorem
- `vectors/conformance.json`: generated vectors

## Vectors

38 vectors in `vectors/conformance.json`:

| Category | Count | Coverage |
| --- | ---: | --- |
| rotate-success | 3 | Ed25519 → Ed25519, Ed25519 → ML-DSA-44, ML-DSA-44 → ML-DSA-44 |
| rotate-reject | 6 | missing old signature, missing new signature, self-rotation, stale nonce replay, wrong scheme, old key after rotation |
| authorize | 4 | current key, wrong key, old key after migration, new ML-DSA-44 key after migration |
| size-boundary | 23 | exact fit and +1 reject at 8,192 B and 12,288 B for each 2-signer pair; 3-ML-DSA-44 boundary; Ed25519 and ML-DSA-44 fee-payer cases |
| multi-step | 2 | Ed25519 → ML-DSA-44 → ML-DSA-44; a rejected replay between two successes |

The generator exits non-zero if any model outcome differs from the expected one, and reruns are byte-identical.

## Scope and limits

- Cryptographic verification is not modelled: Ed25519 / ML-DSA-44 signature checks, typed signer address derivation, and key-byte encoding are out of scope.
- Key identifiers are abstract `Nat` labels. Distinct schemes with the same identifier are still distinguished by the scheme tag on each signer entry.
- The TxV2 message layout itself is not re-modelled here. Byte budgets reuse the txv2-lean convention that serialized size equals message length plus typed signature bytes.
- Account ownership, rent, and program invocation are not modelled. The account is treated as a program-owned record at a fixed address.
- Fee-payer theorems cover signature-byte accounting only. They do not model fee deduction.

## License

MIT. See [LICENSE](LICENSE).
