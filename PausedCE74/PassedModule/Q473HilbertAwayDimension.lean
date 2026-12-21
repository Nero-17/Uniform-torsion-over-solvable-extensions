import Q473HilbertBranchOrder
import CommonChartRank
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false

theorem hilbertAwayDimension473 {R : Type} [CommRing R] (g : R) :
    ringKrullDim (Localization.Away g) ≤ ringKrullDim R := by
  let j : Spec (CommRingCat.of (Localization.Away g)) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))
  letI : IsOpenImmersion j := by
    unfold j
    infer_instance
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R]
  exact hilbert_branch_dimension_le j j.continuous j.isOpenEmbedding.injective

#print axioms hilbertAwayDimension473
end Q473Plus.Effect.Payload
