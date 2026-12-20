import Legendre473BaseLift
import Legendre473GlueScheme

namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem legendre_common_source
    (s : Spec (CommRingCat.of (Chart false))) (t : Spec (CommRingCat.of (Chart true)))
    (h : legendreInl s = legendreInr t) : t ∈ Set.range glueRight := by
  obtain ⟨k, fi, fj, z, _, hz⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (span glueLeft glueRight)
      (i := WalkingSpan.left) (j := WalkingSpan.right) (xi := s) (xj := t)).mp h
  obtain (⟨⟩ | ⟨⟨⟩⟩) := k
  · have hf : fj = WalkingSpan.Hom.snd := Subsingleton.elim _ _
    rw [hf] at hz
    exact ⟨z, hz⟩
  · change WidePushoutShape.Hom WalkingSpan.left WalkingSpan.right at fj
    cases fj
  · change WidePushoutShape.Hom WalkingSpan.right WalkingSpan.left at fi
    cases fi

theorem legendre_field_disjoint {K : Type} [Field K] [Algebra ℚ K]
    (f : Chart false →ₐ[ℚ] K) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ legendreInl ≠
      Spec.map (CommRingCat.ofHom (infinityEval K).toRingHom) ≫ legendreInr := by
  intro h
  have hp := congrArg (fun g : Spec (CommRingCat.of K) ⟶ legendreScheme =>
    g (default : PrimeSpectrum K)) h
  simp only [Scheme.Hom.comp_apply] at hp
  obtain ⟨z, hz⟩ := legendre_common_source _ _ hp
  have hr : Spec.map (CommRingCat.ofHom (infinityEval K).toRingHom)
      (default : PrimeSpectrum K) ∈
      Set.range (PrimeSpectrum.comap (algebraMap (Chart true) (Overlap true))) := by
    refine ⟨Spec.map (overlapEquiv false).toRingEquiv.toCommRingCatIso.hom z, ?_⟩
    exact hz
  rw [PrimeSpectrum.localization_away_comap_range (Overlap true) (x true)] at hr
  change infinityEval K (x true) ∉ (default : PrimeSpectrum K).asIdeal at hr
  apply hr
  rw [infinityEval, chartEval_x]
  exact Ideal.zero_mem _

end Q473.Legendre473
