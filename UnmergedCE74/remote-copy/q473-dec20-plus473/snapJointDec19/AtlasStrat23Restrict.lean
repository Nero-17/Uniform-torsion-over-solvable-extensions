import AtlasStrat23Model
import AtlasStrat23Support

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Strat22 Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {K B T : Type} [Field K]

theorem chart_restrict (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (h : Good (Strat22.chartFamily E g)) :
    Good (chartFamily E g) ∧ (size (chartFamily E g)).1 ≤ (size (Strat22.chartFamily E g)).1 ∧
      (size (chartFamily E g)).2 ≤ (size (Strat22.chartFamily E g)).2 := by
  obtain ⟨⟨G,r,d,bd,fd⟩,eq,ha,p⟩ := attained h
  change G = Strat22.chartFamily E g at eq
  subst G
  let H := chartFamily E g
  have dim : topologicalKrullDim H.B < d := by
    change topologicalKrullDim ↥(Set.univ : Set H.B) < d at bd
    exact lt_of_le_of_lt (Homeomorph.Set.univ H.B).symm.isInducing.topologicalKrullDim_le bd
  let b : Ranked K := ⟨H,r,d,lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) dim,
    fun y _ => fd y trivial⟩
  have t : AtlasLocal b := ⟨ha.good,ha.t,ha.π,ha.compact,ha.compactBase,chart_base E g,ha.total,
    lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) dim⟩
  rw [← p]
  exact ⟨⟨b,rfl,t⟩,least b rfl t⟩

#print axioms chart_restrict
end Q473Plus.Effect.FiniteProof.Strat23Support
