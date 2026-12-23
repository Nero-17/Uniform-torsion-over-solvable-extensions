import Mathlib

open scoped TensorProduct
open TensorProduct

namespace Q473.S06_17200

private theorem simple_extension (F K D : Type*) [Field F] [Field K] [DivisionRing D]
    [Algebra F K] [Algebra F D] [Algebra.IsCentral F D] :
    IsSimpleRing (K ⊗[F] D) := by
  classical
  let b := Module.Free.chooseBasis F K
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := D) b
  have L (x : K ⊗[F] D) (d : D) (i : Module.Free.ChooseBasisIndex F K) :
      E (((1 : K) ⊗ₜ[F] d) * x) i = d * E x i := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul k a =>
      simp only [E, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        equivFinsuppOfBasisLeft_apply_tmul_apply, mul_smul_comm]
    | add x y hx hy => simp [mul_add, hx, hy]
  have R (x : K ⊗[F] D) (d : D) (i : Module.Free.ChooseBasisIndex F K) :
      E (x * ((1 : K) ⊗ₜ[F] d)) i = E x i * d := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul k a =>
      simp only [E, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        equivFinsuppOfBasisLeft_apply_tmul_apply, smul_mul_assoc]
    | add x y hx hy => simp [add_mul, hx, hy]
  refine ⟨{ eq_bot_or_eq_top := ?_ }⟩
  intro I
  by_cases h : I = ⊥
  · exact Or.inl h
  right
  have ex : ∃ x : K ⊗[F] D, x ∈ I ∧ x ≠ 0 := by
    by_contra! hn
    exact h (bot_unique fun x hx => by
      rw [hn x hx]
      exact (⊥ : TwoSidedIdeal (K ⊗[F] D)).zero_mem)
  obtain ⟨x, ⟨hx, hx0⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun x => x ∈ I ∧ x ≠ 0) (fun x => (E x).support.card) ex
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (show E x ≠ 0 by simpa using hx0)
  have hn := Finsupp.mem_support_iff.mp hi
  let y := x * ((1 : K) ⊗ₜ[F] (E x i)⁻¹)
  have hy : y ∈ I := I.mul_mem_right _ _ hx
  have yi : E y i = 1 := by unfold y; rw [R, mul_inv_cancel₀ hn]
  have yc (d : D) : ((1 : K) ⊗ₜ[F] d) * y - y * ((1 : K) ⊗ₜ[F] d) = 0 := by
    by_contra hz
    have hm := hmin ⟨I.sub_mem (I.mul_mem_left _ _ hy) (I.mul_mem_right _ _ hy), hz⟩
    let z := ((1 : K) ⊗ₜ[F] d) * y - y * ((1 : K) ⊗ₜ[F] d)
    have hlt : (E z).support.card < (E x).support.card := by
      apply Finset.card_lt_card
      constructor
      · intro j hj
        by_contra hjx
        have hzero : E x j = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hjx)
        apply Finsupp.mem_support_iff.mp hj
        have hyj : E y j = 0 := by unfold y; rw [R, hzero, zero_mul]
        simp only [z, map_sub, Finsupp.sub_apply, L, R, hyj, zero_mul, mul_zero, sub_self]
      · intro hsub
        have hzi := Finsupp.mem_support_iff.mp (hsub hi)
        apply hzi
        simp only [z, map_sub, Finsupp.sub_apply, L, R, yi, one_mul, mul_one, sub_self]
    exact (not_le_of_gt hlt) (hm hlt.le)
  have hc (j : Module.Free.ChooseBasisIndex F K) :
      ∃ a : F, algebraMap F D a = E y j := by
    apply Algebra.mem_bot.mp
    apply Algebra.IsCentral.out (K := F) (D := D)
    apply Subalgebra.mem_center_iff.mpr
    intro d
    have H := congrArg (fun z => E z j) (yc d)
    simpa only [map_sub, Finsupp.sub_apply, L, R, map_zero, Finsupp.zero_apply,
      sub_eq_zero] using H
  choose a ha using hc
  let k := ∑ j ∈ (E y).support, a j • b j
  have yk : y = k ⊗ₜ[F] (1 : D) := by
    calc
      y = E.symm (E y) := (E.symm_apply_apply y).symm
      _ = k ⊗ₜ[F] (1 : D) := by
        change (TensorProduct.equivFinsuppOfBasisLeft b).symm (E y) = _
        rw [equivFinsuppOfBasisLeft_symm_apply]
        unfold Finsupp.sum k
        rw [sum_tmul]
        apply Finset.sum_congr rfl
        intro j _
        rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ha]
  have hk : k ≠ 0 := by
    intro hk
    rw [yk, hk, zero_tmul, map_zero, Finsupp.zero_apply] at yi
    exact zero_ne_one yi
  apply (TwoSidedIdeal.one_mem_iff I).mp
  rw [yk] at hy
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hk, one_mul,
    ← Algebra.TensorProduct.one_def] using I.mul_mem_left (k⁻¹ ⊗ₜ[F] (1 : D)) _ hy

theorem split_extension {F D K : Type*} [Field F] [NumberField F]
    [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    [Field K] [CharZero K] [IsAlgClosed K] (σ : F →ₐ[ℚ] K)
    {s : ℕ} (hd : Module.finrank F D = s ^ 2) :
    letI : Algebra F K := σ.toRingHom.toAlgebra
    Nonempty ((K ⊗[F] D) ≃ₐ[K] Matrix (Fin s) (Fin s) K) := by
  letI : Algebra F K := σ.toRingHom.toAlgebra
  letI := simple_extension F K D
  obtain ⟨n, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed K (K ⊗[F] D)
  have h : s ^ 2 = n * n := by
    simpa only [Module.finrank_baseChange, hd, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one] using e.toLinearEquiv.finrank_eq
  have : s = n := by nlinarith
  subst s
  exact ⟨e⟩

end Q473.S06_17200
