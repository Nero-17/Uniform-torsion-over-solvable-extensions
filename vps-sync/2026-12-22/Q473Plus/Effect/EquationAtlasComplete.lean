import Q473Plus.Effect.ProjectiveOverlapCheck
import Q473Plus.Effect.ChartPrimeExtension
import Q473Plus.Effect.PairMeetingForward
import Q473Plus.Effect.ChartExtensionDomain
import Q473Plus.Effect.CodedAtlas
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
variable {K I Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Fintype I]
    [DecidableEq K] [Encodable K] {n : ℕ}
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (e : Fin n ≃ I) (E : Fin n → List (Formula K (Fin n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
theorem equation_atlas_complete (r : allPatchRelations π g e E) (solve : Query K Empty → Bool)
    (ref : SimmonsTowsner Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    ∃ c, equationAtlasCheck solve E c = true := by
  apply (equation_atlas_check_iff solve ref correct E).mpr
  refine ⟨⟨?_,?_⟩,projective_overlap_check Ω π g e E r,pair_meeting_forward π g e E r⟩
  · have hx : g (genericPoint X) ∈ iSup (coordOpen (I := I)) := by rw [coord_cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine ⟨e.symm i,(liveIndices_spec π g e E r _).mpr ?_⟩
    rw [e.apply_symm_apply]
    exact ⟨⟨genericPoint X,hi⟩⟩
  intro i hi
  have hn := (liveIndices_spec π g e E r i).mp hi
  let U := g ⁻¹ᵁ coordOpen (e i)
  have hu : IsAffineOpen U := projective_affine g π ⟨e i,hn⟩
  let _ := (baseRing π U).toAlgebra
  have sm : Algebra.Smooth K Γ(X,U) := by
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X,U)))) := by
      rw [← rechart_base hu (RingEquiv.refl _) π (fun _ => rfl)]
      infer_instance
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  exact ⟨validJacobianInput (fun j => g.app _ (coordRatio (e j) (e i)))
    (all_chart_generates π g e i) (E i) (r i),
    chart_prime_extension Ω π g e E r i (chart_extension_domain (Ω := Ω) π hu)⟩
end Q473Plus.Effect.Payload
