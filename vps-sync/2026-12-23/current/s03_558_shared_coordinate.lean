import Mathlib

namespace Q473.Shared558
variable {K : Type*} [Field K] {n : ℕ}

def relation (K : Type*) [Field K] (i j : Fin n) :
    ((Fin n → K) × (Fin n → K)) →ₗ[K] K where
  toFun z := z.2 j + z.1 i
  map_add' a b := by simp <;> abel
  map_smul' c a := by simp [mul_add]

theorem codim (i j : Fin n) :
    Module.finrank K (((Fin n → K) × (Fin n → K)) ⧸
      LinearMap.ker (relation K i j)) = 1 := by
  have hs : Function.Surjective (relation K i j) := by
    intro a
    exact ⟨(fun _ => a, fun _ => 0), zero_add a⟩
  rw [((relation K i j).quotKerEquivOfSurjective hs).finrank_eq]
  simp

theorem image_iff (hn : 3 ≤ n) (i j : Fin n) (x y : Fin n → K) :
    (∃ X : Matrix (Fin n) (Fin n) K, X.trace = 0 ∧
      (∀ a, X a j = x a) ∧ (∀ b, -X i b = y b)) ↔
      (x,y) ∈ LinearMap.ker (relation K i j) := by
  change _ ↔ y j + x i = 0
  constructor
  · rintro ⟨X, _, hx, hy⟩
    rw [← hy j, ← hx i, neg_add_cancel]
  intro h
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    by_contra! H
    have sub : (Finset.univ : Finset (Fin n)) ⊆ {i,j} := by
      intro a _
      by_cases ha : a = i
      · simp [ha]
      · simp [H a ha]
    have le := Finset.card_le_card sub
    have hi := Finset.card_insert_le i ({j} : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at le
    rw [Finset.card_singleton] at hi
    omega
  let A : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun a b => if b = j then x a else if a = i then -y b else 0
  let D : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun a b => if a = k ∧ b = k then A.trace else 0
  have hd : D.trace = A.trace := by
    simp [Matrix.trace, Matrix.diag_apply, D]
  refine ⟨A - D, by rw [Matrix.trace_sub, hd, sub_self], ?_, ?_⟩
  · intro a
    simp [A, D, Ne.symm hkj]
  · intro b
    by_cases hb : b = j
    · subst b
      simp only [Matrix.sub_apply, A, D, Matrix.of_apply, if_true,
        Ne.symm hki, false_and, if_false, sub_zero]
      linear_combination -h
    · simp [A, D, hb, Ne.symm hki]

end Q473.Shared558
