import Mathlib

namespace Q473.CE74.Models1623

theorem norm_lower (x : ℝ) (hx : 0 < x) (n : ℤ) (h : x ^ 2 = n) :
    1 ≤ x := by
  have hp : (0 : ℝ) < n := h ▸ sq_pos_of_pos hx
  have hi : (0 : ℤ) < n := by exact_mod_cast hp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  nlinarith

theorem last_bound {r : ℕ} (d : ℝ) (v : Fin r → ℝ)
    (hv : ∀ i, 1 ≤ v i)
    (minkowski : (∏ i, v i) ≤ (r : ℝ) ^ r * Real.sqrt d) (k : Fin r) :
    v k ≤ (r : ℝ) ^ r * Real.sqrt d := by
  apply le_trans _ minkowski
  rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ k)]
  exact le_mul_of_one_le_right (by linarith [hv k])
    (Finset.one_le_prod₀ (fun i _ => hv i))

theorem entries {A : Type*} [Mul A] (n : A → ℝ) (b : A → A → ℤ)
    (nn : ∀ x, 0 ≤ n x) (submul : ∀ x y, n (x * y) ≤ n x * n y)
    (cs : ∀ x y, |(b x y : ℝ)| ≤ n x * n y)
    (x y z : A) (B : ℝ) (hx : n x ≤ B) (hy : n y ≤ B) (hz : n z ≤ B) :
    |(b x y : ℝ)| ≤ B ^ 2 ∧ |(b (x * y) z : ℝ)| ≤ B ^ 3 := by
  have hB := (nn x).trans hx
  have hxy := mul_le_mul hx hy (nn y) hB
  constructor
  · simpa only [sq] using (cs x y).trans hxy
  · calc
      _ ≤ n (x * y) * n z := cs _ _
      _ ≤ B * B * B := mul_le_mul ((submul x y).trans hxy) hz (nn z)
        (mul_nonneg hB hB)
      _ = B ^ 3 := by ring

theorem recover {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ)
    (hG : IsUnit G.det) (c t : Fin r → ℚ) (h : G.mulVec c = t) :
    c = (G⁻¹).mulVec t := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]

/-- A bounded-index overlattice is recorded by its subgroup of the finite
denominator quotient. Enumerating all subsets includes every subgroup. -/
def tables (r B : ℕ) (Q : Type) [Fintype Q] :=
  (Fin r → Fin r → Fin (2 * B ^ 2 + 1)) ×
  (Fin r → Fin r → Fin r → Fin (2 * B ^ 3 + 1)) × Finset Q

theorem enumerate (r B : ℕ) (Q : Type) [Fintype Q] :
    ∃ s : Finset (tables r B Q), ∀ t, t ∈ s := by
  classical
  unfold tables
  exact ⟨Finset.univ, fun _ => Finset.mem_univ _⟩

end Q473.CE74.Models1623
