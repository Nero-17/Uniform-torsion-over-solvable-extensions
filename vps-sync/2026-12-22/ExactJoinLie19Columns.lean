import Mathlib

namespace Q473Plus.Lie.Greenberg

variable {R σ ι : Type} [CommRing R] [Fintype σ] [Fintype ι] [DecidableEq σ]

def injectStep (c : ι → σ) (v : ι → R) (j : σ) : R :=
  ∑ i, if c i = j then v i else 0

theorem injectStep_add (c : ι → σ) (v w : ι → R) :
    injectStep c (v + w) = injectStep c v + injectStep c w := by
  funext j
  simp only [injectStep, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i = j <;> simp [h]

@[simp]
theorem injectStep_zero (c : ι → σ) :
    injectStep c (0 : ι → R) = 0 := by
  funext j
  simp [injectStep]

theorem injectStep_dvd (c : ι → σ) (p : R) (s : ℕ) (v : ι → R)
    (hv : ∀ i, p ^ s ∣ v i) :
    ∀ j, p ^ s ∣ injectStep c v j := by
  intro j
  unfold injectStep
  apply Finset.dvd_sum
  intro i _
  by_cases h : c i = j
  · simpa [h] using hv i
  · simp [h]

theorem injectStep_dot (c : ι → σ) (d : σ → R) (v : ι → R) :
    ∑ j, d j * injectStep c v j = ∑ i, d (c i) * v i := by
  simp only [injectStep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite]

theorem continuous_injectStep [TopologicalSpace R] [ContinuousAdd R]
    (c : ι → σ) :
    Continuous (injectStep c : (ι → R) → σ → R) := by
  apply continuous_pi
  intro j
  change Continuous (fun v : ι → R => ∑ i, if c i = j then v i else 0)
  apply continuous_finsetSum
  intro i _
  by_cases h : c i = j
  · simp only [h,if_true]
    exact continuous_apply i
  · simp only [h,if_false]
    exact continuous_const

end Q473Plus.Lie.Greenberg
