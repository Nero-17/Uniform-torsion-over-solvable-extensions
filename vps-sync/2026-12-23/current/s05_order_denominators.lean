import Mathlib

namespace Q473.OrderDenominators
open scoped TensorProduct
noncomputable section

variable {E : Type*} [Ring E]

def ι : E →+* ℚ ⊗[ℤ] E :=
  (Algebra.TensorProduct.includeRight : E →ₐ[ℤ] ℚ ⊗[ℤ] E).toRingHom

theorem iota_apply (e : E) : ι e = (1 : ℚ) ⊗ₜ[ℤ] e := rfl

theorem clearDen (x : ℚ ⊗[ℤ] E) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ e : E, n • x = ι e := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | tmul q e =>
    refine ⟨q.den, q.den_ne_zero, q.num • e, ?_⟩
    have h : (q.den : ℤ) • q = q.num • (1 : ℚ) := by
      rw [zsmul_eq_mul, Int.cast_natCast, Rat.den_mul_eq_num, zsmul_eq_mul, mul_one]
    rw [iota_apply, ← natCast_zsmul, TensorProduct.smul_tmul', h,
      TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨m, hm, a, ha⟩ := hx
    obtain ⟨n, hn, b, hb⟩ := hy
    refine ⟨m * n, mul_ne_zero hm hn, n • a + m • b, ?_⟩
    rw [smul_add, map_add, map_nsmul, map_nsmul, ← ha, ← hb,
      ← mul_smul, ← mul_smul, Nat.mul_comm n m]

theorem common {I : Type*} [Finite I] (x : I → ℚ ⊗[ℤ] E) :
    ∃ d : ℕ, 0 < d ∧ ∃ e : I → E, ∀ i, d • x i = ι (e i) := by
  classical
  letI := Fintype.ofFinite I
  choose n hn a ha using fun i => clearDen (x i)
  let d := ∏ i, n i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have hdiv (i : I) : n i ∣ d := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  choose k hk using fun i => show ∃ k, d = n i * k from hdiv i
  refine ⟨d, Nat.pos_of_ne_zero hd, fun i => k i • a i, ?_⟩
  intro i
  rw [hk i, Nat.mul_comm, mul_smul, ha i, map_nsmul]

theorem order_common {n : ℕ} (_b : Module.Basis (Fin n) ℤ E)
    {I : Type*} [Finite I] (x : I → ℚ ⊗[ℤ] E) :
    ∃ d : ℕ, 0 < d ∧ ∃ e : I → E, ∀ i, d • x i = (1 : ℚ) ⊗ₜ[ℤ] e i :=
  common x

end
end Q473.OrderDenominators
