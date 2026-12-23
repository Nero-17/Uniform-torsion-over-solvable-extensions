import Mathlib

namespace Q473.Cyclic2225

universe u

/-- Finite-extension form of Lie's theorem on the solvable quotient is
an external input. The action is written in ambient coordinates. -/
theorem common_line {K : Type u} [Field K] [CharZero K]
    {D L Q : Type u} [Fintype D] [LieRing Q] [LieAlgebra K Q]
    [FiniteDimensional K Q] [LieAlgebra.IsSolvable Q]
    (A : L → Module.End K (D → K)) (I : Set L)
    (ideal : ∀ x ∈ I, ∀ y, ∃ z ∈ I, ∀ w, A x (A y w) = A y (A x w) + A z w)
    (v : D → K) (nv : v ≠ 0) (kills : ∀ x ∈ I, A x v = 0)
    (C : Submodule K (D → K)) (hv : v ∈ C)
    (cyclic : ∀ W : Submodule K (D → K), v ∈ W →
      (∀ y w, w ∈ W → A y w ∈ W) → C ≤ W)
    (q : L → Q)
    (B : ∀ (E : Type u) [Field E] [Algebra K E], Q → Module.End E (D → E))
    (extA : ∀ (E : Type u) [Field E] [Algebra K E], L → Module.End E (D → E))
    (extC : ∀ (E : Type u) [Field E] [Algebra K E], Submodule E (D → E))
    (factor : (∀ x ∈ I, ∀ w ∈ C, A x w = 0) →
      ∀ (E : Type u) [Field E] [Algebra K E], ∀ x w, w ∈ extC E →
        extA E x w = B E (q x) w)
    (lie : LieAlgebra.IsSolvable Q → C ≠ ⊥ →
      ∃ (E : Type u) (_ : Field E) (_ : Algebra K E), FiniteDimensional K E ∧
        ∃ w ∈ extC E, w ≠ 0 ∧ ∀ y, ∃ a : E, B E y w = a • w) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra K E), FiniteDimensional K E ∧
      ∃ w ∈ extC E, w ≠ 0 ∧ ∀ x, ∃ a : E, extA E x w = a • w := by
  let W : Submodule K (D → K) :=
    { carrier := {w | ∀ x ∈ I, A x w = 0}
      zero_mem' := fun x _ => map_zero (A x)
      add_mem' := by
        intro a b ha hb x hx
        rw [map_add, ha x hx, hb x hx, add_zero]
      smul_mem' := by
        intro a b hb x hx
        rw [map_smul, hb x hx, smul_zero] }
  have le : C ≤ W := by
    apply cyclic W kills
    intro y w hw x hx
    obtain ⟨z, hz, eq⟩ := ideal x hx y
    rw [eq, hw x hx, hw z hz, map_zero, add_zero]
  have ne : C ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hv
    exact nv hv
  obtain ⟨E, f, alg, fin, w, hw, nw, eig⟩ := lie inferInstance ne
  letI := f
  letI := alg
  refine ⟨E, f, alg, fin, w, hw, nw, ?_⟩
  intro x
  rw [factor (fun y hy b hb => le hb y hy) E x w hw]
  exact eig (q x)

end Q473.Cyclic2225
