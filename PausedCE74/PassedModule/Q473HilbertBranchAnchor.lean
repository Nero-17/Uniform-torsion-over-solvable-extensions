import Q473HilbertBranchOrder
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert_branch_anchor_integral473 {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (g : X ⟶ Y) [LocallyOfFiniteType g] (bij : Function.Bijective g)
    [∀ Z : irreducibleComponents X, QuasiSober Z.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    (anchor : irreducibleComponents X)
    (lower : topologicalKrullDim (closure ({genericPoint Y} : Set Y)) ≤
      topologicalKrullDim anchor.val)
    (pure : ∀ Z : irreducibleComponents X, topologicalKrullDim anchor.val ≤
      topologicalKrullDim Z.val)
    (generic : ∀ Z : irreducibleComponents X, ∃ z : X, IsGenericPoint z Z.val)
    (drop : ∀ y : Y, y ≠ genericPoint Y → topologicalKrullDim (closure ({y} : Set Y)) <
      topologicalKrullDim (closure ({genericPoint Y} : Set Y))) :
    LocallyQuasiFinite g ∧ IsIntegral X := by
  refine ⟨LocallyQuasiFinite.of_injective bij.1, hilbert_integral_of_generic_images g bij ?_⟩
  intro Z
  obtain ⟨z, hz⟩ := generic Z
  refine ⟨z, hz, ?_⟩
  by_contra hn
  have upper := (hilbert_branch_image_bound g bij.1 Z z hz).2
  exact (not_lt_of_ge ((lower.trans (pure Z)).trans upper)) (drop (g z) hn)
end Q473Plus.Effect.Payload
