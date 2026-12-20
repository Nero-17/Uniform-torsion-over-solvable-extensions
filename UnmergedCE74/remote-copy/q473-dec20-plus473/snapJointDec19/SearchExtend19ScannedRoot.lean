import SearchExtend19RootCodes
import SearchEmbeddingScan

namespace Q473Plus.Effect.FiniteProof.Extend19
open Payload Polynomial
set_option synthInstance.maxSize 6500

theorem scanRootOK (i j : ℕ) (hj : absoluteAccept j = true)
    (p r : Coeff) (hp : decodeCoeff p = absoluteRational i) (n : ℕ) :
    letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
    ∀ [DecidableEq (AdjoinRoot (absoluteRational j))],
    embeddingScan (AdjoinRoot.root (absoluteRational j)) p n = some r ↔
      Encodable.decode n = some r ∧ rootOK i j hj r := by
  letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
  letI := absoluteNumberField j hj
  intro inst
  rw [embeddingScan_spec, ← decode_value, hp]
  rfl

#print axioms scanRootOK
end Q473Plus.Effect.FiniteProof.Extend19
