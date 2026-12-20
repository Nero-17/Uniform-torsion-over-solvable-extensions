import SearchExtend19Tower
import SearchExtend19Absolute

namespace Q473Plus.Effect.FiniteProof.Extend19
open Payload Polynomial
set_option synthInstance.maxSize 6500
set_option maxHeartbeats 1200000

abbrev model (i : ℕ) := AdjoinRoot (absoluteRational i)

noncomputable def modelField (i : ℕ) (hi : absoluteAccept i = true) : Field (model i) := by
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
  exact inferInstanceAs (Field (AdjoinRoot (absoluteRational i)))

noncomputable def modelMap (i j : ℕ) (hj : absoluteAccept j = true)
    [Fact (Irreducible (absoluteRational j))]
    (r : Coeff) (hr : aeval (Payload.value (AdjoinRoot.root (absoluteRational j)) r)
      (absoluteRational i) = 0) : model i →+* model j :=
  ((absoluteCandidate_iff i j hj r).mp hr).exists.choose.toRingHom

theorem modelMap_root (i j : ℕ) (hj : absoluteAccept j = true)
    [Fact (Irreducible (absoluteRational j))]
    (r : Coeff) (hr : aeval (Payload.value (AdjoinRoot.root (absoluteRational j)) r)
      (absoluteRational i) = 0) :
    modelMap i j hj r hr (AdjoinRoot.root (absoluteRational i)) =
      Payload.value (AdjoinRoot.root (absoluteRational j)) r :=
  ((absoluteCandidate_iff i j hj r).mp hr).exists.choose_spec

#print axioms modelMap_root
end Q473Plus.Effect.FiniteProof.Extend19
