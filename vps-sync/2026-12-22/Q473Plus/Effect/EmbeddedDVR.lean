import Mathlib

namespace Q473Plus.Effect.Degree

theorem embedded_dvr {K : Type} [Field K] (A : Subring K) [IsFractionRing A K]
    (P : Ideal A) [P.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime P)] :
    ∃ O : ValuationSubring K, IsDiscreteValuationRing O ∧ A ≤ O.toSubring ∧
      ∀ x : K, x ∈ O → ∃ a : A, a ∉ P ∧ (a : K) * x ∈ A ∧ (a : K) ≠ 0 ∧ (a : K)⁻¹ ∈ O := by
  let B := Localization.AtPrime P
  have h : P.primeCompl ≤ nonZeroDivisors A := by
    intro a ha
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    exact fun e => (show a ∉ P from ha) (e.symm ▸ P.zero_mem)
  letI : Algebra B K :=
    IsLocalization.localizationAlgebraOfSubmonoidLe B K P.primeCompl (nonZeroDivisors A) h
  letI : IsScalarTower A B K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le B K P.primeCompl (nonZeroDivisors A) h
  letI : IsFractionRing B K :=
    IsFractionRing.isFractionRing_of_isLocalization P.primeCompl B K h
  let O := ((IsDiscreteValuationRing.maximalIdeal B).valuation K).valuationSubring
  have image : Subring.map (algebraMap B K) ⊤ = O.toSubring :=
    IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
  refine ⟨O, inferInstance, ?_, ?_⟩
  · rw [← image]
    intro x hx
    refine Subring.mem_map.mpr ⟨algebraMap A B ⟨x,hx⟩, trivial, ?_⟩
    exact (IsScalarTower.algebraMap_apply A B K ⟨x,hx⟩).symm
  · intro x hx
    change x ∈ O.toSubring at hx
    rw [← image] at hx
    obtain ⟨y, _, rfl⟩ := Subring.mem_map.mp hx
    obtain ⟨p, hp⟩ := IsLocalization.surj P.primeCompl y
    refine ⟨p.2.val, p.2.property, ?_⟩
    have eq := congrArg (algebraMap B K) hp
    rw [map_mul, ← IsScalarTower.algebraMap_apply A B K,
      ← IsScalarTower.algebraMap_apply A B K] at eq
    have mem : algebraMap A K p.2.val * algebraMap B K y ∈ A := by
      rw [mul_comm, eq]
      exact p.1.property
    have nz : (p.2.val : K) ≠ 0 := fun hzero =>
      p.2.property ((show p.2.val = 0 from Subtype.ext hzero).symm ▸ P.zero_mem)
    refine ⟨mem,nz,?_⟩
    change (p.2.val : K)⁻¹ ∈ O.toSubring
    rw [← image]
    obtain ⟨u,hu⟩ := (IsLocalization.map_units B p.2).exists_right_inv
    refine Subring.mem_map.mpr ⟨u,trivial,?_⟩
    apply mul_left_cancel₀ nz
    rw [mul_inv_cancel₀ nz]
    change algebraMap A K p.2.val * algebraMap B K u = 1
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, hu, map_one]

end Q473Plus.Effect.Degree

