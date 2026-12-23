import Mathlib

namespace Q473.CE74.Torsion1939

def exceptional (D g C : ℕ) : Finset ℕ :=
  (Finset.range (max D (max (2*g+1) C) + 1)).filter Nat.Prime

theorem bound {A : Type*} [AddCommGroup A] (D g C : ℕ)
    (rankOne : ℕ → Prop)
    (exclude : ∀ l : ℕ, l.Prime → D < l → 2*g+1 < l → C < l → ¬ rankOne l)
    (produce : ∀ l : ℕ, l.Prime → D < l → 2*g+1 < l → C < l →
      ∀ y : A, y ≠ 0 → l • y = 0 → rankOne l)
    (x : A) (finite : 0 < addOrderOf x)
    (l : ℕ) (prime : l.Prime) (div : l ∣ addOrderOf x) :
    l ∈ exceptional D g C := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, prime⟩
  by_contra! large
  have hd : D < l := by omega
  have hg : 2*g+1 < l := by omega
  have hc : C < l := by omega
  apply exclude l prime hd hg hc
  apply produce l prime hd hg hc ((addOrderOf x / l) • x)
  · intro zero
    have h := (addOrderOf_dvd_iff_nsmul_eq_zero).2 zero
    have pos := Nat.div_pos (Nat.le_of_dvd finite div) prime.pos
    exact (Nat.not_le_of_lt (Nat.div_lt_self finite prime.one_lt)) (Nat.le_of_dvd pos h)
  · rw [← mul_smul, Nat.mul_div_cancel' div, addOrderOf_nsmul_eq_zero]

end Q473.CE74.Torsion1939
#print axioms Q473.CE74.Torsion1939.bound
