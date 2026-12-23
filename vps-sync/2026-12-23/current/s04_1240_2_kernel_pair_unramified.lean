import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.KernelPair1240
universe u

theorem unramified_of_etale_fst {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Etale (pullback.fst f f)] :
    IsOpenImmersion (pullback.diagonal f) ∧ FormallyUnramified f := by
  haveI : Etale (pullback.diagonal f ≫ pullback.fst f f) := by
    rw [pullback.diagonal_fst]
    infer_instance
  haveI : Etale (pullback.diagonal f) :=
    Etale.of_comp (pullback.diagonal f) (pullback.fst f f)
  haveI : IsOpenImmersion (pullback.diagonal f) :=
    IsOpenImmersion.of_flat_of_mono (pullback.diagonal f)
  exact ⟨inferInstance, inferInstance⟩

end Q473.KernelPair1240
