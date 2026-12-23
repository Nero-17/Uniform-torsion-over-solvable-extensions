import Mathlib

namespace Q473.CE74.RegularTrace1506

theorem principalRightSplit {A : Type*} [Ring A] [IsSemisimpleRing A] :
    ∀ x : A, ∃ p : A → A, (∀ a b, p (a * b) = p a * b) ∧
      (∀ a, ∃ b, p a = x * b) ∧ (∀ b, p (x * b) = x * b) := by
  intro x
  let I : Submodule A A := Submodule.span A {x}
  obtain ⟨J, hJ⟩ := exists_isCompl I
  have hone : (1 : A) ∈ I ⊔ J := by
    rw [hJ.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hone
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hu
  change y * x = u at hy
  have hx : x ∈ I := Submodule.subset_span (Set.mem_singleton x)
  have eq : x * u + x * v = x := by rw [← mul_add, huv, mul_one]
  have hvI : x * v ∈ I := by
    rw [show x * v = x - x * u from by exact eq_sub_of_add_eq (by rw [add_comm]; exact eq)]
    exact I.sub_mem hx (I.smul_mem x hu)
  have hz : x * v = 0 :=
    (Submodule.disjoint_def.mp hJ.disjoint) (x * v) hvI (J.smul_mem x hv)
  rw [hz, add_zero, ← hy, ← mul_assoc] at eq
  refine ⟨fun a => x * y * a, fun a b => (mul_assoc _ _ _).symm,
    fun a => ⟨y * a, mul_assoc _ _ _⟩, ?_⟩
  intro b
  change x * y * (x * b) = x * b
  rw [← mul_assoc, eq]

end Q473.CE74.RegularTrace1506
