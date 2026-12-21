import Mathlib

namespace Q473Plus.Cad

theorem volume_coset_fixed_intersection {G : Type*} [Group G]
    (H : ℕ → Subgroup G) (down : Antitone H) (γ : G) :
    Antitone (fun n => {x : G | (γ * x : G) ∈
      (fun y : G => (y : G ⧸ H n)) ⁻¹' {(x : G ⧸ H n)}}) ∧
    (⋂ n, {x : G | ((γ * x : G) : G ⧸ H n) = (x : G ⧸ H n)}) =
      {x : G | ((γ * x : G) : G ⧸ (⨅ n, H n)) = (x : G ⧸ (⨅ n, H n))} := by
  constructor
  · intro i j hij x hx
    change ((γ * x : G) : G ⧸ H j) = (x : G ⧸ H j) at hx
    change ((γ * x : G) : G ⧸ H i) = (x : G ⧸ H i)
    exact QuotientGroup.eq.mpr (down hij (QuotientGroup.eq.mp hx))
  · ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, QuotientGroup.eq, Subgroup.mem_iInf]

end Q473Plus.Cad
