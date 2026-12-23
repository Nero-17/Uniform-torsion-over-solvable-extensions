import Mathlib

namespace Q473.PrimeLog

variable {ι : Type} (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)

include hp hinj in
theorem independent : LinearIndependent ℚ (fun i => Real.log (p i : ℝ)) := by
  classical
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [linearIndependent_iff']
  intro s z hz i hi
  let P (a : ι → ℕ) := ∏ j ∈ s, p j ^ a j
  have positiveP (a : ι → ℕ) : 0 < (P a : ℝ) := by
    exact_mod_cast (show 0 < P a from Finset.prod_pos fun j _ => pow_pos (hp j).pos _)
  have coeff (a : ι → ℕ) : (P a).factorization (p i) = a i := by
    unfold P
    rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [(hp i).factorization_pow, Finsupp.single_eq_same]
    · intro j _ hji
      rw [(hp j).factorization_pow, Finsupp.single_eq_of_ne (hinj.ne (Ne.symm hji))]
  have logs (a : ι → ℕ) : Real.log (P a : ℝ) =
      ∑ j ∈ s, (a j : ℝ) * Real.log (p j : ℝ) := by
    unfold P
    rw [Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_pow, Real.log_pow]
    · intro j _
      exact_mod_cast pow_ne_zero (a j) (hp j).ne_zero
  let a := fun j => (z j).toNat
  let b := fun j => (-z j).toNat
  have eq : P a = P b := by
    suffices h : (P a : ℝ) = (P b : ℝ) by exact_mod_cast h
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (positiveP a)) (Set.mem_Ioi.mpr (positiveP b))
    rw [logs, logs, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) hz
    intro j _
    have hj : (a j : ℤ) - (b j : ℤ) = z j := by unfold a b; omega
    have hr : (a j : ℝ) - (b j : ℝ) = (z j : ℝ) := by exact_mod_cast hj
    rw [← sub_mul, hr, zsmul_eq_mul]
  have h : a i = b i := (coeff a).symm.trans ((congrArg (fun n : ℕ => n.factorization (p i)) eq).trans (coeff b))
  unfold a b at h
  omega

include hp hinj in
theorem phase_eq (s : Finset ι) (a b : ι → ℚ)
    (h : ∑ i ∈ s, (a i : ℝ) * Real.log (p i : ℝ) =
         ∑ i ∈ s, (b i : ℝ) * Real.log (p i : ℝ)) :
    ∀ i ∈ s, a i = b i := by
  apply (linearIndependent_iff'ₛ.mp (independent p hp hinj)) s a b
  simpa only [Rat.smul_def] using h

end Q473.PrimeLog

