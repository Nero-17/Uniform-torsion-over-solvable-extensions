import Mathlib

open scoped IntermediateField.algebraAdjoinAdjoin
open MvPolynomial

namespace Q473.S04

theorem fg_degree_bound (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Algebra.EssFiniteType F L] :
    ∃ N : ℕ, ∀ E : IntermediateField F L, FiniteDimensional F E →
      Module.finrank F E ≤ N := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F L
  let T := IntermediateField.adjoin F (Set.range x)
  let A := Algebra.adjoin F (Set.range x)
  letI : Algebra.IsAlgebraic T L := hx.isAlgebraic_field
  letI : Algebra.EssFiniteType T L := .of_comp F T L
  letI : Module.Finite T L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  refine ⟨Module.finrank T L, ?_⟩
  intro E hE
  let b := Module.finBasis F E
  let v : Fin (Module.finrank F E) → L := fun i ↦ b i
  have hv : LinearIndependent T v := by
    apply (LinearIndependent.iff_fractionRing A T).mp
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    let p := fun j ↦ hx.1.repr (g j)
    have hp : ∑ j, C (b j) * MvPolynomial.map (algebraMap F E) (p j) = 0 := by
      apply (algebraicIndependent_iff_injective_aeval.mp (hx.1.extendScalars E))
      rw [map_sum, map_zero]
      refine Eq.trans (Finset.sum_congr rfl ?_) hg
      intro j _
      rw [map_mul, aeval_C, aeval_map_algebraMap, show p j = hx.1.repr (g j) from rfl,
        hx.1.aeval_repr, mul_comm]
      rfl
    have hi : p i = 0 := by
      apply MvPolynomial.ext
      intro m
      have hm := congrArg (fun q : MvPolynomial ι E ↦ q.coeff m) hp
      simp only [coeff_sum, coeff_C_mul, coeff_map, show (0 : MvPolynomial ι E).coeff m = 0 from rfl] at hm
      have hs : ∑ j, (p j).coeff m • b j = 0 := by
        simpa only [Algebra.smul_def, mul_comm] using hm
      rw [show (0 : MvPolynomial ι F).coeff m = 0 from rfl]
      exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hs i
    apply hx.1.aevalEquiv.symm.injective
    rw [map_zero]
    exact hi
  simpa using hv.fintype_card_le_finrank

end Q473.S04
