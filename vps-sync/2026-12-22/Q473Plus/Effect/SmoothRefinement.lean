import Q473Plus.Effect.GenericChartBasis
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Localization.LocalizationLocalization
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

theorem smooth_affine_refinement {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K))
    [Smooth π] (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R))) :
    ∃ t : Finset R, Ideal.span (t : Set R) = ⊤ ∧
      ∀ r ∈ t, r ≠ 0 ∧ Algebra.IsStandardSmooth K (Localization.Away r) := by
  classical
  have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
    rw [← base]; infer_instance
  have : Algebra.Smooth K R := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  obtain ⟨s,hs,hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth K R
  obtain ⟨t,sub,ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  refine ⟨t.erase 0,?_,?_⟩
  · apply top_unique
    rw [← ht]
    apply Ideal.span_le.mpr
    intro r hr
    by_cases eq : r = 0
    · exact eq.symm ▸ (Ideal.zero_mem _)
    · exact Ideal.subset_span (Finset.mem_erase.mpr ⟨eq,hr⟩)
  · intro r hr
    obtain ⟨nz,mem⟩ := Finset.mem_erase.mp hr
    exact ⟨nz,hstd r (sub mem)⟩

variable [IsDomain R] (F : Type) [Field F] [Algebra K F] [Algebra R F]
  [IsScalarTower K R F] [IsFractionRing R F]

omit [IsDomain R] in
theorem standard_generic_basis [Algebra.IsStandardSmooth K R] :
    ∃ (ι σ : Type) (_ : Finite σ) (_ : Finite ι)
      (P : Algebra.SubmersivePresentation K R ι σ)
      (e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin (finrank F (KaehlerDifferential K F))),
      ∀ i, genericChartBasis P e F i = D K F (algebraMap R F (P.val (e.symm i))) := by
  classical
  obtain ⟨ι,σ,hσ,hι,⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := K) (S := R)
  let b := P.basisKaehler.ofIsLocalizedModule F (nonZeroDivisors R) (KaehlerDifferential.map K K R F)
  let e := Finite.equivFinOfCardEq (α := ((Set.range P.map)ᶜ : Set ι))
    (show Nat.card _ = finrank F (KaehlerDifferential K F) by
      let _ := Fintype.ofFinite ((Set.range P.map)ᶜ : Set ι)
      rw [Nat.card_eq_fintype_card,finrank_eq_card_basis b])
  exact ⟨ι,σ,hσ,hι,P,e,genericChartBasis_apply P e F⟩
end
end Q473Plus.Effect.Payload

