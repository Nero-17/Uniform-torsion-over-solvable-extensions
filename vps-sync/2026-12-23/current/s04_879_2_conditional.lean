import Mathlib

noncomputable section
namespace Q473.CE74.Height879
variable {K I J V : Type*} [Field K] [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]

def maximum (v : AbsoluteValue K ℝ) (x : I → K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => v (x i))

def monomials (b : ℕ) (x : I → K) (m : Fin b → I) : K :=
  ∏ j, x (m j)

theorem pure_max (v : AbsoluteValue K ℝ) (b : ℕ) (x : I → K) :
    ∃ i : I, maximum v (monomials b x) = v (monomials b x (fun _ => i)) ∧
      v (monomials b x (fun _ => i)) = maximum v x ^ b := by
  classical
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => v (x j)) Finset.univ_nonempty
  have h : maximum v x = v (x i) := by
    unfold maximum
    exact le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' (fun j => v (x j)) hi)
  have hp : v (monomials b x (fun _ => i)) = maximum v x ^ b := by
    simp [monomials, h, map_pow]
  refine ⟨i, le_antisymm ?_ ?_, hp⟩
  · rw [hp,h]
    unfold maximum
    apply Finset.sup'_le
    intro m _
    simp only [monomials, map_prod]
    calc
      _ ≤ ∏ _j : Fin b, v (x i) :=
        by
          have bound (s : Finset (Fin b)) :
              (∏ j ∈ s, v (x (m j))) ≤ ∏ _j ∈ s, v (x i) := by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert j s hj ih =>
              rw [Finset.prod_insert hj, Finset.prod_insert hj]
              exact mul_le_mul (hmax (m j) (Finset.mem_univ _)) ih
                (Finset.prod_nonneg fun k _ => v.nonneg (x (m k))) (v.nonneg _)
          exact bound Finset.univ
      _ = _ := by simp
  · exact Finset.le_sup' (fun m => v (monomials b x m)) (Finset.mem_univ _)

theorem positive (v : AbsoluteValue K ℝ) (x : I → K) (hx : ∃ i, x i ≠ 0) :
    0 < maximum v x := by
  obtain ⟨i,hi⟩ := hx
  exact lt_of_lt_of_le (v.pos hi) (Finset.le_sup' (fun j => v (x j)) (Finset.mem_univ i))

def height (v : V → AbsoluteValue K ℝ) (weight : V → ℝ) (x : I → K) : ℝ :=
  ∑' w, weight w * Real.log (maximum (v w) x)

theorem monomial_height (v : V → AbsoluteValue K ℝ) (weight : V → ℝ)
    (b : ℕ) (x : I → K) :
    height v weight (monomials b x) = (b : ℝ) * height v weight x := by
  unfold height
  rw [← tsum_mul_left]
  apply tsum_congr
  intro w
  obtain ⟨i,h,hp⟩ := pure_max (v w) b x
  rw [h,hp,Real.log_pow]
  ring

/-- The slots of Theorem A both receive the same ordered pair of arrays. -/
def slots (b : ℕ) (x : I → K) (t : J → K) :
    Fin 2 → ((Fin b → I) → K) × (J → K) :=
  fun _ => (monomials b x, t)

theorem both_slots (v : V → AbsoluteValue K ℝ) (weight : V → ℝ)
    (b : ℕ) (x : I → K) (t : J → K)
    (hx : ∃ i, x i ≠ 0) (ht : ∃ j, t j ≠ 0) :
    ∀ a : Fin 2,
      (∀ w, 0 < maximum (v w) (slots b x t a).1 ∧
        0 < maximum (v w) (slots b x t a).2) ∧
      height v weight (slots b x t a).1 - height v weight (slots b x t a).2 =
        (b : ℝ) * height v weight x - height v weight t := by
  intro a
  constructor
  · intro w
    obtain ⟨i,h,hp⟩ := pure_max (v w) b x
    exact ⟨(h.trans hp).symm ▸ pow_pos (positive (v w) x hx) b, positive (v w) t ht⟩
  · exact congrArg (fun z => z - height v weight t) (monomial_height v weight b x)

end Q473.CE74.Height879
