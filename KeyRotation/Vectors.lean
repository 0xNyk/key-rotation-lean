/-
  KeyRotation.Vectors

  Deterministic conformance-vector generator. Every vector is classified by
  the executable model in KeyRotation.Model / ByteBudget. The generator
  exits non-zero if any model outcome differs from the expected outcome,
  and writes byte-identical JSON on every rerun.
-/
import KeyRotation.Model
import KeyRotation.ByteBudget

namespace KeyRotation
namespace Vectors

def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else acc.push c) ""

def jstr (s : String) : String := "\"" ++ jsonEscape s ++ "\""

inductive J where
  | str (s : String)
  | num (n : Int)
  | bool (b : Bool)
  | null
  | arr (xs : List J)
  | obj (kvs : List (String × J))

partial def J.render : J → String
  | .str s => jstr s
  | .num n => toString n
  | .bool b => if b then "true" else "false"
  | .null => "null"
  | .arr xs => "[" ++ String.intercalate ", " (xs.map J.render) ++ "]"
  | .obj kvs =>
      "{" ++ String.intercalate ", " (kvs.map fun kv => jstr kv.1 ++ ": " ++ kv.2.render) ++ "}"

def schemeJson (s : Scheme) : J := .str s.name

def signerJson (s : Signer) : J :=
  .obj [("key", .num s.key), ("scheme", schemeJson s.scheme)]

def accountJson (a : Account) : J :=
  .obj [
    ("address", .num a.address),
    ("currentKey", .num a.currentKey),
    ("scheme", schemeJson a.scheme),
    ("rotationNonce", .num a.rotationNonce)
  ]

def ixJson (ix : RotateIx) : J :=
  .obj [
    ("nextKey", .num ix.nextKey),
    ("nextScheme", schemeJson ix.nextScheme),
    ("expectedNonce", .num ix.expectedNonce),
    ("signers", .arr (ix.signers.map signerJson))
  ]

structure RotateVec where
  id : String
  category : String
  description : String
  before : Account
  ix : RotateIx
  expectedSuccess : Bool
  expectedAfter : Account

structure AuthVec where
  id : String
  category : String
  description : String
  account : Account
  signers : List Signer
  expectedAuthorized : Bool

structure SizeVec where
  id : String
  category : String
  description : String
  schemes : List Scheme
  messageLen : Nat
  limit : Nat
  expectedFits : Bool

structure ChainVec where
  id : String
  category : String
  description : String
  initial : Account
  steps : List RotateIx
  expectedFinal : Account
  expectedSuccesses : Nat

def rotateVecOk (v : RotateVec) : Bool :=
  let ok := rotatePre v.before v.ix
  let after := rotate v.before v.ix
  ok == v.expectedSuccess && after == v.expectedAfter &&
    (if ok then
      after.address == v.before.address &&
      after.currentKey == v.ix.nextKey &&
      after.scheme == v.ix.nextScheme &&
      after.rotationNonce == v.before.rotationNonce + 1
    else
      after == v.before)

def authVecOk (v : AuthVec) : Bool :=
  authorize v.account v.signers == v.expectedAuthorized

def sizeVecOk (v : SizeVec) : Bool :=
  let sigBytes := v.schemes.foldl (fun acc s => acc + ByteBudget.typedLen s) 0
  ByteBudget.fits v.limit v.messageLen sigBytes == v.expectedFits

def chainVecOk (v : ChainVec) : Bool :=
  let final := applyRotations v.initial v.steps
  let n := successCount v.initial v.steps
  final == v.expectedFinal &&
    n == v.expectedSuccesses &&
    final.address == v.initial.address &&
    final.rotationNonce == v.initial.rotationNonce + n

def rotateJson (v : RotateVec) : J :=
  let after := rotate v.before v.ix
  let ok := rotatePre v.before v.ix
  .obj [
    ("id", .str v.id),
    ("category", .str v.category),
    ("kind", .str "rotate"),
    ("description", .str v.description),
    ("before", accountJson v.before),
    ("instruction", ixJson v.ix),
    ("expectedSuccess", .bool v.expectedSuccess),
    ("modelSuccess", .bool ok),
    ("expectedAfter", accountJson v.expectedAfter),
    ("modelAfter", accountJson after),
    ("match", .bool (rotateVecOk v))
  ]

def authJson (v : AuthVec) : J :=
  .obj [
    ("id", .str v.id),
    ("category", .str v.category),
    ("kind", .str "authorize"),
    ("description", .str v.description),
    ("account", accountJson v.account),
    ("signers", .arr (v.signers.map signerJson)),
    ("expectedAuthorized", .bool v.expectedAuthorized),
    ("modelAuthorized", .bool (authorize v.account v.signers)),
    ("match", .bool (authVecOk v))
  ]

def sizeJson (v : SizeVec) : J :=
  let sigBytes := v.schemes.foldl (fun acc s => acc + ByteBudget.typedLen s) 0
  let total := ByteBudget.txSize v.messageLen sigBytes
  .obj [
    ("id", .str v.id),
    ("category", .str v.category),
    ("kind", .str "size"),
    ("description", .str v.description),
    ("schemes", .arr (v.schemes.map schemeJson)),
    ("messageLen", .num v.messageLen),
    ("sigBytes", .num sigBytes),
    ("totalBytes", .num total),
    ("limit", .num v.limit),
    ("expectedFits", .bool v.expectedFits),
    ("modelFits", .bool (ByteBudget.fits v.limit v.messageLen sigBytes)),
    ("match", .bool (sizeVecOk v))
  ]

def chainJson (v : ChainVec) : J :=
  let final := applyRotations v.initial v.steps
  .obj [
    ("id", .str v.id),
    ("category", .str v.category),
    ("kind", .str "chain"),
    ("description", .str v.description),
    ("initial", accountJson v.initial),
    ("steps", .arr (v.steps.map ixJson)),
    ("expectedFinal", accountJson v.expectedFinal),
    ("modelFinal", accountJson final),
    ("expectedSuccesses", .num v.expectedSuccesses),
    ("modelSuccesses", .num (successCount v.initial v.steps)),
    ("match", .bool (chainVecOk v))
  ]

def acc0 (scheme : Scheme) (key : KeyId) : Account :=
  { address := 42, currentKey := key, scheme := scheme, rotationNonce := 0 }

def both (k1 : KeyId) (s1 : Scheme) (k2 : KeyId) (s2 : Scheme) : List Signer :=
  [{ key := k1, scheme := s1 }, { key := k2, scheme := s2 }]

def rotateVecs : List RotateVec :=
  let ed := acc0 .ed25519 1
  let pq := acc0 .mldsa44 10
  let ixEdEd : RotateIx :=
    { nextKey := 2, nextScheme := .ed25519, expectedNonce := 0
      signers := both 1 .ed25519 2 .ed25519 }
  let ixEdPq : RotateIx :=
    { nextKey := 11, nextScheme := .mldsa44, expectedNonce := 0
      signers := both 1 .ed25519 11 .mldsa44 }
  let ixPqPq : RotateIx :=
    { nextKey := 12, nextScheme := .mldsa44, expectedNonce := 0
      signers := both 10 .mldsa44 12 .mldsa44 }
  let afterEdEd : Account :=
    { address := 42, currentKey := 2, scheme := .ed25519, rotationNonce := 1 }
  let afterEdPq : Account :=
    { address := 42, currentKey := 11, scheme := .mldsa44, rotationNonce := 1 }
  let afterPqPq : Account :=
    { address := 42, currentKey := 12, scheme := .mldsa44, rotationNonce := 1 }
  [
    { id := "rotate-ed25519-to-ed25519"
      category := "rotate-success"
      description := "2-of-2 Ed25519 -> Ed25519 rotation succeeds and increments the nonce"
      before := ed, ix := ixEdEd, expectedSuccess := true, expectedAfter := afterEdEd },
    { id := "rotate-ed25519-to-mldsa44"
      category := "rotate-success"
      description := "2-of-2 Ed25519 -> ML-DSA-44 migration succeeds; address is preserved"
      before := ed, ix := ixEdPq, expectedSuccess := true, expectedAfter := afterEdPq },
    { id := "rotate-mldsa44-to-mldsa44"
      category := "rotate-success"
      description := "2-of-2 ML-DSA-44 -> ML-DSA-44 rotation succeeds"
      before := pq, ix := ixPqPq, expectedSuccess := true, expectedAfter := afterPqPq },
    { id := "rotate-missing-old-signature"
      category := "rotate-reject"
      description := "Missing current-key signature is rejected; account state is unchanged"
      before := ed
      ix := { ixEdPq with signers := [{ key := 11, scheme := .mldsa44 }] }
      expectedSuccess := false, expectedAfter := ed },
    { id := "rotate-missing-new-signature"
      category := "rotate-reject"
      description := "Missing next-key signature is rejected; account state is unchanged"
      before := ed
      ix := { ixEdPq with signers := [{ key := 1, scheme := .ed25519 }] }
      expectedSuccess := false, expectedAfter := ed },
    { id := "rotate-self-rotation-rejected"
      category := "rotate-reject"
      description := "Self-rotation (nextKey = currentKey) is rejected even with both signatures"
      before := ed
      ix := { nextKey := 1, nextScheme := .ed25519, expectedNonce := 0
              signers := both 1 .ed25519 1 .ed25519 }
      expectedSuccess := false, expectedAfter := ed },
    { id := "rotate-stale-nonce"
      category := "rotate-reject"
      description := "Replay of a succeeded rotation with the old expectedNonce is rejected"
      before := afterEdPq
      ix := ixEdPq
      expectedSuccess := false, expectedAfter := afterEdPq },
    { id := "rotate-wrong-scheme-old-key"
      category := "rotate-reject"
      description := "Current key signed under the wrong scheme does not satisfy 2-of-2"
      before := ed
      ix := { ixEdPq with signers := both 1 .mldsa44 11 .mldsa44 }
      expectedSuccess := false, expectedAfter := ed },
    { id := "rotate-old-key-after-rotation"
      category := "rotate-reject"
      description := "After rotation, the old key cannot initiate a further rotation"
      before := afterEdPq
      ix := { nextKey := 13, nextScheme := .mldsa44, expectedNonce := 1
              signers := both 1 .ed25519 13 .mldsa44 }
      expectedSuccess := false, expectedAfter := afterEdPq }
  ]

def authVecs : List AuthVec :=
  let ed := acc0 .ed25519 1
  let migrated : Account :=
    { address := 42, currentKey := 11, scheme := .mldsa44, rotationNonce := 1 }
  [
    { id := "authorize-current-ed25519"
      category := "authorize"
      description := "Current Ed25519 key authorizes an ordinary action"
      account := ed
      signers := [{ key := 1, scheme := .ed25519 }]
      expectedAuthorized := true },
    { id := "authorize-wrong-key"
      category := "authorize"
      description := "A non-current key cannot authorize"
      account := ed
      signers := [{ key := 2, scheme := .ed25519 }]
      expectedAuthorized := false },
    { id := "authorize-old-key-after-pq-migration"
      category := "authorize"
      description := "After Ed25519 -> ML-DSA-44 rotation, the old Ed25519 key cannot authorize"
      account := migrated
      signers := [{ key := 1, scheme := .ed25519 }]
      expectedAuthorized := false },
    { id := "authorize-new-mldsa44-after-migration"
      category := "authorize"
      description := "After migration, the new ML-DSA-44 key authorizes"
      account := migrated
      signers := [{ key := 11, scheme := .mldsa44 }]
      expectedAuthorized := true }
  ]

def sizePair (idPrefix desc : String) (a b : Scheme) (limit maxMsg : Nat) : List SizeVec :=
  [
    { id := s!"{idPrefix}-{limit}-exact-fit"
      category := "size-boundary"
      description := s!"{desc}: message {maxMsg} B plus typed signatures equals {limit} B"
      schemes := [a, b]
      messageLen := maxMsg
      limit := limit
      expectedFits := true },
    { id := s!"{idPrefix}-{limit}-plus-one"
      category := "size-boundary"
      description := s!"{desc}: message {maxMsg + 1} B exceeds the {limit} B limit by one byte"
      schemes := [a, b]
      messageLen := maxMsg + 1
      limit := limit
      expectedFits := false }
  ]

def sizeVecs : List SizeVec :=
  sizePair "ed25519-ed25519" "Ed25519 -> Ed25519 (130 B signatures)" .ed25519 .ed25519 8192 8062 ++
  sizePair "ed25519-ed25519" "Ed25519 -> Ed25519 (130 B signatures)" .ed25519 .ed25519 12288 12158 ++
  sizePair "ed25519-mldsa44" "Ed25519 -> ML-DSA-44 (3799 B signatures)" .ed25519 .mldsa44 8192 4393 ++
  sizePair "ed25519-mldsa44" "Ed25519 -> ML-DSA-44 (3799 B signatures)" .ed25519 .mldsa44 12288 8489 ++
  sizePair "mldsa44-ed25519" "ML-DSA-44 -> Ed25519 (3799 B signatures)" .mldsa44 .ed25519 8192 4393 ++
  sizePair "mldsa44-ed25519" "ML-DSA-44 -> Ed25519 (3799 B signatures)" .mldsa44 .ed25519 12288 8489 ++
  sizePair "mldsa44-mldsa44" "ML-DSA-44 -> ML-DSA-44 (7468 B signatures)" .mldsa44 .mldsa44 8192 724 ++
  sizePair "mldsa44-mldsa44" "ML-DSA-44 -> ML-DSA-44 (7468 B signatures)" .mldsa44 .mldsa44 12288 4820 ++
  [
    { id := "three-mldsa44-8192-impossible"
      category := "size-boundary"
      description := "3 ML-DSA-44 typed signatures occupy 11202 B and cannot fit in 8192 B"
      schemes := [.mldsa44, .mldsa44, .mldsa44]
      messageLen := 0
      limit := 8192
      expectedFits := false },
    { id := "three-mldsa44-12288-exact-fit"
      category := "size-boundary"
      description := "3 ML-DSA-44 signers: message 1086 B plus 11202 B signatures equals 12288 B"
      schemes := [.mldsa44, .mldsa44, .mldsa44]
      messageLen := 1086
      limit := 12288
      expectedFits := true },
    { id := "three-mldsa44-12288-plus-one"
      category := "size-boundary"
      description := "3 ML-DSA-44 signers: message 1087 B exceeds 12288 B by one byte"
      schemes := [.mldsa44, .mldsa44, .mldsa44]
      messageLen := 1087
      limit := 12288
      expectedFits := false },
    { id := "fee-ed25519-two-mldsa44-8192-exact-fit"
      category := "size-boundary"
      description := "Ed25519 fee payer + two ML-DSA-44 rotation signers: 659 B message fits in 8192 B"
      schemes := [.ed25519, .mldsa44, .mldsa44]
      messageLen := 659
      limit := 8192
      expectedFits := true },
    { id := "fee-ed25519-two-mldsa44-8192-plus-one"
      category := "size-boundary"
      description := "Ed25519 fee payer + two ML-DSA-44 rotation signers: 660 B message exceeds 8192 B"
      schemes := [.ed25519, .mldsa44, .mldsa44]
      messageLen := 660
      limit := 8192
      expectedFits := false },
    { id := "fee-mldsa44-two-ed25519-8192-exact-fit"
      category := "size-boundary"
      description := "ML-DSA-44 fee payer + two Ed25519 rotation signers: 4328 B message fits in 8192 B"
      schemes := [.mldsa44, .ed25519, .ed25519]
      messageLen := 4328
      limit := 8192
      expectedFits := true },
    { id := "fee-mldsa44-two-ed25519-8192-plus-one"
      category := "size-boundary"
      description := "ML-DSA-44 fee payer + two Ed25519 rotation signers: 4329 B message exceeds 8192 B"
      schemes := [.mldsa44, .ed25519, .ed25519]
      messageLen := 4329
      limit := 8192
      expectedFits := false }
  ]

def chainVecs : List ChainVec :=
  let initial := acc0 .ed25519 1
  let step1 : RotateIx :=
    { nextKey := 11, nextScheme := .mldsa44, expectedNonce := 0
      signers := both 1 .ed25519 11 .mldsa44 }
  let step2 : RotateIx :=
    { nextKey := 12, nextScheme := .mldsa44, expectedNonce := 1
      signers := both 11 .mldsa44 12 .mldsa44 }
  let final : Account :=
    { address := 42, currentKey := 12, scheme := .mldsa44, rotationNonce := 2 }
  [
    { id := "chain-ed25519-to-mldsa44-to-mldsa44"
      category := "multi-step"
      description := "Ed25519 -> ML-DSA-44 -> ML-DSA-44: address is unchanged and nonce equals 2"
      initial := initial
      steps := [step1, step2]
      expectedFinal := final
      expectedSuccesses := 2 },
    { id := "chain-failed-step-does-not-advance-nonce"
      category := "multi-step"
      description := "A rejected replay between two successes leaves nonce equal to the success count"
      initial := initial
      steps := [step1, step1, step2]
      expectedFinal := final
      expectedSuccesses := 2 }
  ]

def countCat (ids : List String) (c : String) : Nat :=
  ids.foldl (fun n x => if x == c then n + 1 else n) 0

def renderFile : String :=
  let rotateJs := rotateVecs.map rotateJson
  let authJs := authVecs.map authJson
  let sizeJs := sizeVecs.map sizeJson
  let chainJs := chainVecs.map chainJson
  let all := rotateJs ++ authJs ++ sizeJs ++ chainJs
  let cats :=
    (rotateVecs.map (·.category) ++ authVecs.map (·.category) ++
      sizeVecs.map (·.category) ++ chainVecs.map (·.category))
  let catNames := ["rotate-success", "rotate-reject", "authorize", "size-boundary", "multi-step"]
  let allMatch :=
    rotateVecs.all rotateVecOk && authVecs.all authVecOk &&
      sizeVecs.all sizeVecOk && chainVecs.all chainVecOk
  let doc : J := .obj [
    ("generator", .str "key-rotation-lean"),
    ("toolchain", .str "Lean 4.36.0"),
    ("notes", .arr [
      .str "Cryptographic verification is not modelled. A signer entry means that key, under that scheme, is treated as having signed.",
      .str "Self-rotation (nextKey = currentKey) is rejected.",
      .str "TxV2 size = message length + typed signature bytes, matching 0xNyk/txv2-lean. Ed25519 typed = 65 B; ML-DSA-44 typed = 3734 B.",
      .str "simd0791Inactive limit = 8192; simd0791Active limit = 12288."
    ]),
    ("vectorCount", .num all.length),
    ("countsByCategory", .obj (catNames.map fun c => (c, .num (countCat cats c)))),
    ("allMatchExpected", .bool allMatch),
    ("vectors", .arr all)
  ]
  doc.render ++ "\n"

def run (args : List String) : IO UInt32 := do
  let outPath := args.head?.getD "vectors/conformance.json"
  IO.FS.createDirAll "vectors"
  IO.FS.writeFile outPath renderFile
  let rotateFail := rotateVecs.filter fun v => !rotateVecOk v
  let authFail := authVecs.filter fun v => !authVecOk v
  let sizeFail := sizeVecs.filter fun v => !sizeVecOk v
  let chainFail := chainVecs.filter fun v => !chainVecOk v
  let total := rotateVecs.length + authVecs.length + sizeVecs.length + chainVecs.length
  IO.println s!"wrote {outPath}: {total} vectors"
  IO.println s!"  rotate-success: {countCat (rotateVecs.map (·.category)) "rotate-success"}"
  IO.println s!"  rotate-reject: {countCat (rotateVecs.map (·.category)) "rotate-reject"}"
  IO.println s!"  authorize: {authVecs.length}"
  IO.println s!"  size-boundary: {sizeVecs.length}"
  IO.println s!"  multi-step: {chainVecs.length}"
  for v in rotateVecs do
    let status := if rotateVecOk v then "ok  " else "FAIL"
    IO.println s!"{status} {v.id} success={rotatePre v.before v.ix}"
  for v in authVecs do
    let status := if authVecOk v then "ok  " else "FAIL"
    IO.println s!"{status} {v.id} authorized={authorize v.account v.signers}"
  for v in sizeVecs do
    let status := if sizeVecOk v then "ok  " else "FAIL"
    let sigBytes := v.schemes.foldl (fun acc s => acc + ByteBudget.typedLen s) 0
    IO.println s!"{status} {v.id} total={v.messageLen + sigBytes} limit={v.limit}"
  for v in chainVecs do
    let status := if chainVecOk v then "ok  " else "FAIL"
    IO.println s!"{status} {v.id} successes={successCount v.initial v.steps}"
  let bad := rotateFail.length + authFail.length + sizeFail.length + chainFail.length
  if bad == 0 then
    IO.println "all vectors match expected outcomes"
    return 0
  else
    IO.eprintln s!"{bad} vector(s) differ from expected outcomes"
    return 1

end Vectors
end KeyRotation
