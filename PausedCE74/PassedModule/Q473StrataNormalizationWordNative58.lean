import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem normalizationWordNative58 {R A ι κ : Type*}
    [CommRing R] [CommRing A] [Fintype κ]
    (f : R →+* A) (X : ι → A) (u : κ → A)
    (M : ι → κ → κ → R) (D : ℕ) (F : ℕ → Set R)
    (zero_mem : ∀ n, (0 : R) ∈ F n) (one_mem : (1 : R) ∈ F 0)
    (add_mem : ∀ n a b, a ∈ F n → b ∈ F n → a + b ∈ F n)
    (mul_mem : ∀ n m a b, a ∈ F n → b ∈ F m → a * b ∈ F (n + m))
    (hM : ∀ i j k, M i j k ∈ F D)
    (action : ∀ i j, X i * u j = ∑ k, f (M i j k) * u k)
    (w : List ι) (j : κ) :
    ∃ c : κ → R, (w.map X).prod * u j = ∑ k, f (c k) * u k ∧
      ∀ k, c k ∈ F (D * w.length) := by
  classical
  induction w with
  | nil =>
    refine ⟨fun k => if k = j then 1 else 0,?_,?_⟩
    · simp
    · intro k
      by_cases h : k = j
      · simpa [h] using one_mem
      · simpa [h] using zero_mem 0
  | cons i w ih =>
    obtain ⟨c,hc,hd⟩ := ih
    refine ⟨fun k => ∑ l, c l * M i l k,?_,?_⟩
    · rw [List.map_cons,List.prod_cons,mul_assoc,hc,Finset.mul_sum]
      calc
        ∑ l, X i * (f (c l) * u l) = ∑ l, ∑ k, f (c l * M i l k) * u k := by
          apply Finset.sum_congr rfl
          intro l _
          rw [mul_left_comm,action,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [map_mul,mul_assoc]
        _ = ∑ k, f (∑ l, c l * M i l k) * u k := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [map_sum,Finset.sum_mul]
    · intro k
      rw [List.length_cons,Nat.mul_succ]
      have aux (s : Finset κ) : (∑ l ∈ s, c l * M i l k) ∈ F (D * w.length + D) := by
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact zero_mem _
        | @insert l s hl ihs =>
          rw [Finset.sum_insert hl]
          exact add_mem _ _ _ (mul_mem _ _ _ _ (hd l) (hM i l k)) ihs
      exact aux Finset.univ

theorem normalizationPolynomialNative58 {K A ι κ : Type*} [Field K]
    [CommRing A] [Fintype κ] {n : ℕ}
    (f : MvPolynomial (Fin n) K →+* A) (X : ι → A) (u : κ → A)
    (M : ι → κ → κ → MvPolynomial (Fin n) K) (D : ℕ)
    (hM : ∀ i j k, (M i j k).totalDegree ≤ D)
    (action : ∀ i j, X i * u j = ∑ k, f (M i j k) * u k)
    (w : List ι) (j : κ) :
    ∃ c : κ → MvPolynomial (Fin n) K,
      (w.map X).prod * u j = ∑ k, f (c k) * u k ∧
      ∀ k, (c k).totalDegree ≤ D * w.length := by
  refine normalizationWordNative58 f X u M D
    (fun d => {p | p.totalDegree ≤ d}) ?_ ?_ ?_ ?_ hM action w j
  · intro d; simp
  · simp
  · intro d a b ha hb
    exact (MvPolynomial.totalDegree_add a b).trans (max_le ha hb)
  · intro d e a b ha hb
    exact (MvPolynomial.totalDegree_mul a b).trans (Nat.add_le_add ha hb)

#print axioms normalizationPolynomialNative58
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
