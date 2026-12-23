import Mathlib

namespace Q473.CE74.NormFrac2741

variable (A K L : Type*) [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

theorem fraction_algebraic : Algebra.IsAlgebraic A K := by
  constructor
  intro z
  obtain ⟨a, b, hb, hz⟩ := IsFractionRing.div_surjective A z
  have h : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hb' : algebraMap A K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr h
  apply IsAlgebraic.iff_exists_smul_integral.mpr
  refine ⟨b, h, ?_⟩
  rw [Algebra.smul_def, ← hz, mul_comm, div_mul_cancel₀ _ hb']
  exact isIntegral_algebraMap

theorem clear_iff (x : L) :
    IsAlgebraic K x ↔ ∃ a : A, a ≠ 0 ∧ IsIntegral A (algebraMap A L a * x) := by
  have inj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  haveI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr inj
  constructor
  · intro hx
    letI : Algebra.IsAlgebraic A K := fraction_algebraic A K
    obtain ⟨a, ha, hi⟩ := (hx.restrictScalars A).exists_integral_multiple
    exact ⟨a, ha, by simpa only [Algebra.smul_def] using hi⟩
  · rintro ⟨a, ha, hi⟩
    have hn := (map_ne_zero_iff _ inj).mpr ha
    have hu : IsIntegral A (algebraMap A L a) := isIntegral_algebraMap
    have hm : algebraMap A L a * x ∈ algebraicClosure K L :=
      mem_algebraicClosure_iff.mpr (hi.tower_top (A := K)).isAlgebraic
    have hd : algebraMap A L a ∈ algebraicClosure K L :=
      mem_algebraicClosure_iff.mpr (hu.tower_top (A := K)).isAlgebraic
    have h := div_mem hm hd
    rw [mul_div_cancel_left₀ _ hn] at h
    exact mem_algebraicClosure_iff.mp h

theorem fractions_eq :
    {x : L | ∃ u v : L, u ∈ integralClosure A L ∧ v ∈ integralClosure A L ∧
      v ≠ 0 ∧ u / v = x} = (algebraicClosure K L : Set L) := by
  ext x
  constructor
  · rintro ⟨u, v, hu, hv, _, rfl⟩
    change IsIntegral A u at hu
    change IsIntegral A v at hv
    change u / v ∈ algebraicClosure K L
    exact div_mem (mem_algebraicClosure_iff.mpr (hu.tower_top (A := K)).isAlgebraic)
      (mem_algebraicClosure_iff.mpr (hv.tower_top (A := K)).isAlgebraic)
  · intro hx
    obtain ⟨a, ha, hi⟩ := (clear_iff A K L x).mp (mem_algebraicClosure_iff.mp hx)
    have inj : Function.Injective (algebraMap A L) := by
      rw [IsScalarTower.algebraMap_eq A K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
    have hn := (map_ne_zero_iff _ inj).mpr ha
    exact ⟨_, algebraMap A L a, hi, isIntegral_algebraMap, hn, mul_div_cancel_left₀ x hn⟩

end Q473.CE74.NormFrac2741
