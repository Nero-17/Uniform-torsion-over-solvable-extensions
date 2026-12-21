import Mathlib
namespace Cartier473
theorem factorOpen98 {R : Type*} [CommRing R] (I J P : Ideal R) (a : R)
    (eq : I * J = Ideal.span {a}) (reg : Function.Injective (fun z : R => a * z))
    (proper : (1 : R) ∉ P) :
    ∃ b ∈ I, ∃ c ∈ J, ∃ u : R, u ∉ P ∧ b * c = a * u := by
  let K : Ideal R := {
    carrier := {z | ∃ t ∈ P, a * t = z}
    zero_mem' := ⟨0,P.zero_mem,mul_zero a⟩
    add_mem' := by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x+y,P.add_mem hx hy,mul_add a x y⟩
    smul_mem' := by
      rintro r _ ⟨t,ht,rfl⟩
      exact ⟨r*t,P.mul_mem_left r ht,by simp only [smul_eq_mul]; ring⟩ }
  by_contra hn
  have le : I * J ≤ K := by
    apply Ideal.mul_le.mpr
    intro b hb c hc
    have mem : b * c ∈ Ideal.span ({a} : Set R) := eq ▸ Ideal.mul_mem_mul hb hc
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp mem
    exact ⟨u,Classical.byContradiction fun h => hn ⟨b,hb,c,hc,u,h,hu⟩,hu.symm⟩
  rw [eq] at le
  obtain ⟨t,ht,he⟩ := le (Ideal.subset_span (Set.mem_singleton a))
  have et : t = 1 := reg (he.trans (mul_one a).symm)
  exact proper (et ▸ ht)
#print axioms factorOpen98
end Cartier473
