import ExactJoinLie19EffectiveOutput

namespace Q473Plus.Lie
open Greenberg Grid.Model Q473.Main

theorem terminal19_greenberg_finite_queries (theory : ∀ r, Decomposition r) 
    (C C' : ℕ → ℕ → ℕ) (D g d : ℕ)
    (first : C (2*g^2) (d*((2*g)^2 * ((2*g)^2).factorial)) =
      C' (2*g^2) (d*((2*g)^2 * ((2*g)^2).factorial)))
    (later : ∀ p : ℕ, p.Prime → p ≤ primeCutoff C D g d →
      C (2*g^2) (d*p^(2*(2*g)^2)) = C' (2*g^2) (d*p^(2*(2*g)^2))) :
    primeCutoff C D g d = primeCutoff C' D g d ∧
    (∀ h, greenberg_layerBound theory C D g d h = greenberg_layerBound theory C' D g d h) ∧
    greenberg_growthCoefficient theory C D g d = greenberg_growthCoefficient theory C' D g d := by
  have cut : primeCutoff C D g d = primeCutoff C' D g d := by
    unfold primeCutoff
    rw [first]
  have depth : ∀ p ∈ (Finset.range (primeCutoff C D g d + 1)).filter Nat.Prime,
      primaryDepth C D g d p = primaryDepth C' D g d p := by
    intro p hp
    obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
    unfold primaryDepth
    rw [later p hprime (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  refine ⟨cut, ?_, ?_⟩
  · intro h
    unfold greenberg_layerBound torsionBound
    rw [← cut]
    refine Finset.prod_congr rfl ?_
    intro p hp
    unfold Grid.Model.greenbergPrimaryExponent
    rw [depth p hp]
  · unfold greenberg_growthCoefficient
    rw [← cut]
    apply congrArg (fun n : ℕ => 2*g*greenbergFastBound theory (2*g)*n)
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [depth p hp]

end Q473Plus.Lie

