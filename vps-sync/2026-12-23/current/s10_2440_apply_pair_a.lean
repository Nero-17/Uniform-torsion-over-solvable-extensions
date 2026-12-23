import Mathlib

namespace Q473.CE74.Cuts2440
open Finset
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def extend (support : I → Finset J) (a : I → J → ℚ) (i : I) (j : J) : ℚ :=
  if j ∈ support i then a i j else 0

def cut (a : I → J → ℚ) (x : J → ℚ) (i : I) : ℚ := ∑ j, a i j * x j

def height (a : I → J → ℚ) (x : J → ℚ) : ℚ := ∑ i, |cut a x i|

theorem restrict_face (a : I → J → ℚ) (s t : Finset J) (hst : s ⊆ t)
    (x : J → ℚ) (hx : ∀ j, j ∉ s → x j = 0) :
    height (extend (fun _ => t) a) x = height a x := by
  unfold height
  apply sum_congr rfl
  intro i _
  congr 1
  unfold cut
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ t
  · simp [extend, hj]
  · simp [hx j (fun h => hj (hst h))]

theorem cut_add (a : I → J → ℚ) (x y : J → ℚ) (i : I) :
    cut a (x+y) i = cut a x i + cut a y i := by
  simp [cut, mul_add, sum_add_distrib]

theorem abs_add_sign (u v : ℚ) : |u+v| = |u| + |v| ↔
    (0 ≤ u ∧ 0 ≤ v) ∨ (u ≤ 0 ∧ v ≤ 0) := by
  simp only [abs_eq_max_neg]
  simp only [max_def]; split_ifs <;> grind

theorem s10_2440_apply_pair_a (a : I → J → ℚ) (x y : J → ℚ) :
    height a (x+y) = height a x + height a y ↔
      ∀ i, (0 ≤ cut a x i ∧ 0 ≤ cut a y i) ∨ (cut a x i ≤ 0 ∧ cut a y i ≤ 0) := by
  unfold height
  simp only [cut_add]
  rw [← sum_add_distrib, eq_comm, ← sub_eq_zero, ← sum_sub_distrib]
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (abs_add_le (cut a x i) (cut a y i)))]
  constructor
  · intro h i
    exact (abs_add_sign _ _).mp (sub_eq_zero.mp (h i (mem_univ i))).symm
  · intro h i _
    exact sub_eq_zero.mpr ((abs_add_sign _ _).mpr (h i)).symm

theorem clear (a : I → J → ℚ) : ∃ d : ℕ, 0 < d ∧
    ∀ i j, ∃ z : ℤ, (d : ℚ) * a i j = z := by
  let d := ∏ p : I × J, (a p.1 p.2).den
  refine ⟨d, Finset.prod_pos (fun p _ => Rat.den_pos _), ?_⟩
  intro i j
  have hd : (a i j).den ∣ d := Finset.dvd_prod_of_mem
    (fun p : I × J => (a p.1 p.2).den) (Finset.mem_univ (i,j))
  obtain ⟨k,hk⟩ := hd
  refine ⟨(a i j).num * (k : ℤ), ?_⟩
  rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  calc
    _ = (a i j * ((a i j).den : ℚ)) * (k : ℚ) := by ring
    _ = _ := by rw [Rat.mul_den_eq_num]

end Q473.CE74.Cuts2440
