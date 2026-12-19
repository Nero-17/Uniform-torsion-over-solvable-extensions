import Q473.CountBridge.RelativeConstants

open scoped nonZeroDivisors
namespace Q473.CountBridge

/-- No normality of the base is needed. An integral basis of the generic
vector space generates a finite algebra with the correct fraction field. -/
theorem finite_constant_model (A k L : Type*) [CommRing A] [IsDomain A]
    [Field k] [Field L] [Algebra A k] [IsFractionRing A k] [Algebra A L]
    [Algebra k L] [IsScalarTower A k L] [FiniteDimensional k L] :
    ∃ B : Subalgebra A L, Module.Finite A B ∧ IsFractionRing B L := by
  classical
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A k L
  let B := Algebra.adjoin A (Set.range b)
  have mem (i : s) : b i ∈ B := Algebra.subset_adjoin (Set.mem_range_self i)
  refine ⟨B, Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range b)
    (Set.forall_mem_range.mpr hb), ?_⟩
  apply IsFractionRing.of_field
  intro z
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ (b.repr z)
  choose c hc using hd
  have he : (d.val : A) • z = ∑ i, algebraMap A L (c i) * b i := by
    conv_lhs => rw [← b.sum_repr z, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_assoc, ← hc i, IsScalarTower.algebraMap_smul, Algebra.smul_def]
  have hn : algebraMap A L d.val ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A k L]
    exact (map_ne_zero (algebraMap k L)).mpr
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property)
  refine ⟨⟨d.val • z, he.symm ▸ B.sum_mem (fun i _ =>
    B.mul_mem (B.algebraMap_mem (c i)) (mem i))⟩, algebraMap A B d.val, ?_⟩
  rw [← IsScalarTower.algebraMap_apply A B L, eq_div_iff hn, mul_comm]
  exact (Algebra.smul_def d.val z).symm

/-- The constant field of a dominant affine map admits a finite model
over its base and is relatively algebraically closed in the source. -/
theorem relative_constant_model (A k K : Type*) [CommRing A] [IsDomain A]
    [Field k] [Field K] [Algebra A k] [IsFractionRing A k] [Algebra k K]
    [Algebra.EssFiniteType k K] :
    let C := algebraicClosure k K
    letI := (algebraMap k C |>.comp (algebraMap A k)).toAlgebra
    ∃ B : Subalgebra A C, Module.Finite A B ∧ IsFractionRing B C ∧
      algebraicClosure C K = ⊥ := by
  intro C
  let : Algebra A C := ((algebraMap k C).comp (algebraMap A k)).toAlgebra
  let : IsScalarTower A k C := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional k C := relative_constants_finite
  obtain ⟨B, h, e⟩ := finite_constant_model A k C
  exact ⟨B, h, e, algebraicClosure.algebraicClosure_eq_bot k K⟩

end Q473.CountBridge
