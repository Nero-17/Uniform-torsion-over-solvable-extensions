import Q473HilbertDimensionFlag
namespace Q473Plus.Effect.Payload
open TopologicalSpace AlgebraicGeometry CategoryTheory

theorem hilbertAffineDimensionFlag473 {W : Scheme.{0}} [Nonempty W]
    (R : CommRingCat.{0}) (e : W ≅ Spec R) {d : ℕ}
    (lower : (d : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ c : Fin (d + 1) → IrreducibleCloseds W, StrictMono c := by
  apply hilbertDimensionFlag473 W
  have eq : topologicalKrullDim W = ringKrullDim R :=
    (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R)
  exact lower.trans eq.ge

#print axioms hilbertAffineDimensionFlag473
end Q473Plus.Effect.Payload
