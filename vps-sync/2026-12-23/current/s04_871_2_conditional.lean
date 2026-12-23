import Mathlib

open Filter
open scoped ENNReal
noncomputable section
namespace Q473.CE74.Big871

variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable (H K : ℕ → Submodule k L) (a : ℕ) (s : L)

/-- Sections are written in compatible rational frames at the generic point. -/
def multiply (m : ℕ) (prod : ∀ x ∈ H m, s ^ m * x ∈ K (m * a)) :
    H m →ₗ[k] K (m * a) where
  toFun x := ⟨s ^ m * x.val, prod x.val x.property⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' c x := by
    apply Subtype.ext
    change s ^ m * (c • x.val) = c • (s ^ m * x.val)
    rw [mul_smul_comm]

theorem multiply_injective (hs : s ≠ 0) (m : ℕ)
    (prod : ∀ x ∈ H m, s ^ m * x ∈ K (m * a)) :
    Function.Injective (multiply H K a s m prod) := by
  intro x y h
  apply Subtype.ext
  exact mul_left_cancel₀ (pow_ne_zero m hs)
    (congrArg (fun z : K (m * a) => z.val) h)

def volume (d : ℕ) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ENNReal.ofReal
    ((d.factorial : ℝ) * Module.finrank k (K n) / (n : ℝ) ^ d)) atTop

theorem positive_volume [∀ n, FiniteDimensional k (K n)]
    (ha : 0 < a) (hs : s ≠ 0)
    (prod : ∀ m, ∀ x ∈ H m, s ^ m * x ∈ K (m * a))
    (d : ℕ) (c : ℝ) (hc : 0 < c)
    (growth : ∀ᶠ m : ℕ in atTop, c * (m : ℝ) ^ d ≤ Module.finrank k (H m)) :
    0 < volume K d := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hd : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
    (show 0 < (d.factorial : ℝ) * c / (a : ℝ) ^ d by positivity)) ?_
  unfold volume
  apply Filter.le_limsup_of_frequently_le'
  rw [Filter.frequently_atTop]
  intro bound
  obtain ⟨m, hg, hm, hb⟩ := (growth.and ((eventually_gt_atTop 0).and
    (eventually_ge_atTop bound))).exists
  refine ⟨m * a, hb.trans (Nat.le_mul_of_pos_right m ha), ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hdim : Module.finrank k (H m) ≤ Module.finrank k (K (m * a)) :=
    LinearMap.finrank_le_finrank_of_injective (multiply_injective H K a s hs m (prod m))
  have h : c * (m : ℝ) ^ d ≤ (Module.finrank k (K (m * a)) : ℝ) :=
    hg.trans (by exact_mod_cast hdim)
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_mul, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = ((d.factorial : ℝ) * (c * (m : ℝ) ^ d)) * (a : ℝ) ^ d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h hd.le) (by positivity)

end Q473.CE74.Big871
#print axioms Q473.CE74.Big871.multiply_injective
#print axioms Q473.CE74.Big871.positive_volume
