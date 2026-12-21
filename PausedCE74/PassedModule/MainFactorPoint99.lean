import MainFactorOpen98
open AlgebraicGeometry CategoryTheory
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem factorPoint99 {X : Scheme.{0}} (U : X.affineOpens) (I : Ideal Γ(X,U.1))
    (n : ℕ) (hn : 0 < n) (a : Γ(X,U.1))
    (eq : I ^ n = Ideal.span {a}) (reg : Function.Injective (fun z : Γ(X,U.1) => a * z))
    (x : X) (hx : x ∈ U.1) :
    ∃ b ∈ I, ∃ c ∈ I ^ (n-1), ∃ u : Γ(X,U.1), x ∈ X.basicOpen u ∧ b * c = a * u := by
  let g := (X.presheaf.germ U.1 x hx).hom
  let P := Ideal.comap g (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
  have proper : (1 : Γ(X,U.1)) ∉ P := by
    intro h
    change ¬ IsUnit (g 1) at h
    exact h (by rw [map_one]; exact isUnit_one)
  have prod : I * I ^ (n-1) = Ideal.span {a} := by
    rw [← pow_succ', Nat.sub_add_cancel hn, eq]
  obtain ⟨b,hb,c,hc,u,hu,h⟩ := factorOpen98 I _ P a prod reg proper
  refine ⟨b,hb,c,hc,u,(X.mem_basicOpen u x hx).mpr ?_,h⟩
  by_contra bad
  exact hu bad
#print axioms factorPoint99
end Cartier473
