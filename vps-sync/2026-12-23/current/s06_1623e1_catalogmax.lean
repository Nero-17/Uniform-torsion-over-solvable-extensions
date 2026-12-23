import s06_1623e1_finmax

namespace Q473.Grid1623.CatalogMax

variable {O : Type*} {L : O → Type*} (r : ∀ o, L o → ℕ)

abbrev Pair := Σ o : O, {ij : L o × L o // 0 < r o ij.1 ∧ r o ij.1 = r o ij.2}

def dim (t : Pair r) : ℕ := r t.1 t.2.val.1

variable (m : Pair r → ℕ)
  (H : ∀ t : Pair r, Submodule ℤ (Matrix (Fin (dim r t)) (Fin (dim r t)) ℤ))
  (B : ∀ t : Pair r, Module.Basis (Fin (m t)) ℤ (H t))

noncomputable def grid (t : Pair r) (x : Fin (m t) → Fin (dim r t + 1)) : H t :=
  ∑ k, ((x k).val : ℤ) • B t k

theorem grid_matrix (t : Pair r) (x : Fin (m t) → Fin (dim r t + 1)) :
    (H t).subtype (grid r m H B t x) = Matrix.of (fun i j : Fin (dim r t) =>
      ∑ k, ((x k).val : ℤ) * (B t k).val i j) := by
  unfold grid
  rw [map_sum]
  ext i j
  simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Submodule.subtype_apply]

theorem catalog_max [Fintype O] [∀ o, Fintype (L o)] :
    ∃ D : ℕ, 0 < D ∧
      (∀ t x, ((grid r m H B t x).val).det.natAbs ≤ D) ∧
      (D = 1 ∨ ∃ t x, ((grid r m H B t x).val).det.natAbs = D) := by
  classical
  let A := fun (t : Pair r) (k : Fin (m t)) => (B t k).val
  have eq (t : Pair r) (x : Fin (m t) → Fin (dim r t + 1)) :
      ((grid r m H B t x).val).det.natAbs = FinMax.value m (dim r) A t x := by
    change ((H t).subtype (grid r m H B t x)).det.natAbs = _
    rw [grid_matrix]
    rfl
  obtain ⟨pos, bound, hit⟩ := FinMax.maximum_spec m (dim r) A
  refine ⟨_, pos, ?_, ?_⟩
  · intro t x
    rw [eq]
    exact bound t x
  · rcases hit with h | ⟨t,x,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨t,x,(eq t x).trans h⟩

#print axioms grid_matrix
#print axioms catalog_max

end Q473.Grid1623.CatalogMax
