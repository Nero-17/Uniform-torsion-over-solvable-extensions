import Q473Plus.Effect.ProjectiveData
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry HomogeneousLocalization MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I : Type} [Fintype I]
abbrev awayChart (j : I) := Away (grading I) (X j)
def awayRatio (i j : I) : awayChart j :=
  HomogeneousLocalization.mk ⟨1,⟨X i,isHomogeneous_X ℤ i⟩,
    ⟨X j,isHomogeneous_X ℤ j⟩,Submonoid.mem_powers _⟩

theorem coordinate_product (j : I) (n : ℕ) (a : I → ℕ) (h : ∑ i, a i = n)
    (hx : (∏ i, (X i : MvPolynomial I ℤ) ^ a i) ∈ grading I (n • (1 : ℕ))) :
    Away.mk (grading I) (isHomogeneous_X ℤ j) n _ hx =
      ∏ i, awayRatio i j ^ a i := by
  apply HomogeneousLocalization.val_injective
  erw [Away.val_mk,Localization.mk_eq_mk',IsLocalization.mk'_eq_iff_eq_mul]
  let v := algebraMap (awayChart j) (Localization.Away (X j : MvPolynomial I ℤ))
  let w := algebraMap (MvPolynomial I ℤ) (Localization.Away (X j : MvPolynomial I ℤ))
  have eq (i : I) : w (X i) = v (awayRatio i j) * w (X j) := by
    change _ = (awayRatio i j).val * _
    unfold awayRatio
    erw [val_mk,Localization.mk_eq_mk']
    exact (IsLocalization.mk'_spec _ _ _).symm
  change w (∏ i, X i ^ a i) = v (∏ i, awayRatio i j ^ a i) * w (X j ^ n)
  rw [map_prod,map_prod,map_pow,← h,← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow,map_pow,eq i,mul_pow]

theorem coordinate_adjoin (j : I) :
    Algebra.adjoin (grading I 0) (Set.range (fun i => awayRatio i j)) = ⊤ := by
  have gen : Algebra.adjoin (grading I 0) (Set.range (X : I → MvPolynomial I ℤ)) = ⊤ := by
    apply top_unique
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ (⟨C a,isHomogeneous_C _ a⟩ : grading I 0)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))
  apply top_unique
  erw [← Away.adjoin_mk_prod_pow_eq_top (𝒜 := grading I) (isHomogeneous_X ℤ j) I X
    gen (fun _ => 1) (isHomogeneous_X ℤ)]
  apply Algebra.adjoin_le
  rintro _ ⟨n,a,ha,_,rfl⟩
  rw [coordinate_product j n a (by simpa using ha)]
  exact Subalgebra.prod_mem _ (fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _)
end
end Q473Plus.Effect.Payload
