import Q473Plus.Effect.FourProductBetti
open scoped TensorProduct
namespace Q473Plus.Effect.RankTables
variable {R S : Type} [Ring R] [Algebra ℚ R] [Ring S]

theorem rational_betti_span (L : Subring R)
    (span : Submodule.span ℚ (L : Set R) = ⊤) :
    ∀ x : R, ∃ n : ℕ, 0 < n ∧ n • x ∈ L := by
  intro x
  have hx : x ∈ Submodule.span ℚ (L : Set R) := by rw [span]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1,one_pos,by simpa using hy⟩
  | zero => exact ⟨1,one_pos,by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨m,hm,ym⟩ := hy
    obtain ⟨n,hn,zn⟩ := hz
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    rw [smul_add,mul_smul,mul_comm m n,mul_smul,smul_comm m n y,smul_comm n m z]
    exact L.add_mem (L.toAddSubgroup.nsmul_mem ym n) (L.toAddSubgroup.nsmul_mem zn m)
  | smul q y _ hy =>
    obtain ⟨m,hm,ym⟩ := hy
    refine ⟨q.den*m,Nat.mul_pos q.den_pos hm,?_⟩
    rw [mul_smul,smul_comm m q,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,
      Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul]
    exact L.toAddSubgroup.zsmul_mem ym q.num

theorem rational_betti_tensor (L : Subring R) (e : S ≃+* L)
    (F : (ℚ ⊗[ℤ] S) →ₐ[ℚ] R) (onto : Function.Surjective F)
    (integral : ∀ s, F (1 ⊗ₜ[ℤ] s) = (e s).val) :
    ∀ x : R, ∃ n : ℕ, 0 < n ∧ n • x ∈ L := by
  apply rational_betti_span
  apply top_unique
  intro x hx; clear hx
  obtain ⟨t,rfl⟩ := onto x
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => rw [map_add]; exact Submodule.add_mem _ ht hu
  | tmul q s =>
    have h : q ⊗ₜ[ℤ] s = q • ((1 : ℚ) ⊗ₜ[ℤ] s) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [h,map_smul,integral]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (e s).property)

end Q473Plus.Effect.RankTables
