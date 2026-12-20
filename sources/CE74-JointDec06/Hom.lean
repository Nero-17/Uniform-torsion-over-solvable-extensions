import Mathlib

namespace Q473.ChartForms

theorem common_degree {ι : Type*} [Fintype ι] (d : ι → ℕ) (a b : ℕ) :
    ∃ c : ℕ, ∀ i, d i ≤ a*b+c := by
  classical
  refine ⟨Finset.univ.sup d - a*b, fun i => ?_⟩
  have : d i ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ i)
  omega

theorem clear_chart {K : Type*} [Field K] (x : K) (hx : x ≠ 0)
    (terms : List (K × ℕ)) (D : ℕ) (hd : ∀ t ∈ terms, t.2 ≤ D) :
    (terms.map (fun t => t.1 / x ^ t.2)).sum * x ^ D =
      (terms.map (fun t => t.1 * x ^ (D - t.2))).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    rw [ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))]
    have ht := hd t (by simp)
    congr 1
    calc
      _ = t.1 / x ^ t.2 * (x ^ t.2 * x ^ (D - t.2)) := by
        rw [← pow_add, Nat.add_sub_of_le ht]
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hx)]

theorem canonical_bound {V : Type*} (places : Finset V)
    (h t s coeff : V → ℝ) (a b c : ℕ)
    (product_formula : ∑ v ∈ places, s v = 0)
    (local_bound : ∀ v ∈ places,
      s v + h v + a * t v + c * h v ≤ (↑a * (b : ℝ) + c) * h v + coeff v) :
    (∑ v ∈ places, h v) ≤
      a * (b * (∑ v ∈ places, h v) - ∑ v ∈ places, t v) +
      ∑ v ∈ places, coeff v := by
  have total := Finset.sum_le_sum local_bound
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, product_formula] at total
  linarith

end Q473.ChartForms
