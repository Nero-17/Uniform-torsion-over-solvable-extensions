import s04_1240_1_smooth_component_open_cover
import s04_1240_3_quasifinite_component_dimension
import s04_934_base_drop

open AlgebraicGeometry CategoryTheory Topology Order TopologicalSpace
namespace Q473.FiniteConnected1240

theorem field_surjective {K : Type} [Field K] {Y : Scheme.{0}} [ConnectedSpace Y]
    (π : Y ⟶ Spec (CommRingCat.of K)) [Smooth π] [QuasiCompact π]
    (f : Y ⟶ Y) [IsFinite f] (hf : f ≫ π = π) : Function.Surjective f := by
  let y : Y := Nonempty.some inferInstance
  have hc := irreducibleComponent_mem_irreducibleComponents y
  have hcl : IsClopen (irreducibleComponent y) :=
    ⟨isClosed_of_mem_irreducibleComponents (irreducibleComponent y) hc, Smooth1240.component_open π _ hc⟩
  have hu : (Set.univ : Set Y) ∈ irreducibleComponents Y := by
    rw [← hcl.eq_univ hc.1.1]
    exact hc
  haveI : IrreducibleSpace Y := (irreducibleSpace_def Y).mpr hu.1
  haveI : AlgebraicGeometry.IsReduced Y := Q473Plus.Effect.RankTables.smoothReduced π
  haveI : AlgebraicGeometry.IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : IsNoetherian Y :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  haveI : LocallyOfFiniteType (f ≫ π) := by rw [hf]; infer_instance
  obtain ⟨n, hn, _⟩ := ComponentDimension1240.function_field_dimension π
  have he : topologicalKrullDim (closure (f '' Set.univ)) = topologicalKrullDim Y := by
    rw [← ComponentDimension1240.component_dimension π f _ hu]
    exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Y).isHomeomorph
  intro z
  have hz : z ∈ closure (f '' Set.univ) := by
    by_contra hz
    have hne : ((closure (f '' Set.univ))ᶜ : Set Y).Nonempty := ⟨z, hz⟩
    have hlt := (BaseDrop934.base_drop hn isClosed_closure.isOpen_compl hne).1
    rw [compl_compl, he] at hlt
    exact lt_irrefl _ hlt
  rw [(f.isClosedMap _ isClosed_univ).closure_eq, Set.image_univ] at hz
  exact hz

theorem finite_connected_fiber_surjective {A S : Scheme.{0}} (p : A ⟶ S)
    [IsProper p] [Smooth p] [GeometricallyConnected p]
    (m : A ⟶ A) [IsFinite m] (hm : m ≫ p = p) : Surjective m := by
  constructor
  intro x
  let s := p x
  let i := p.fiberι s
  let π := p.fiberToSpecResidueField s
  have hpb : IsPullback i π p (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback p (S.fromSpecResidueField s)
  have hw : (i ≫ m) ≫ p = π ≫ S.fromSpecResidueField s := by
    rw [Category.assoc, hm]
    exact hpb.w
  let u := hpb.lift (i ≫ m) π hw
  have hi : u ≫ i = i ≫ m := hpb.lift_fst _ _ _
  have hπ : u ≫ π = π := hpb.lift_snd _ _ _
  have hsq : IsPullback i u m i := by
    refine IsPullback.of_bot ?_ hi.symm hpb
    rw [hπ, hm]
    exact hpb
  haveI : IsFinite u := MorphismProperty.of_isPullback hsq inferInstance
  haveI : Smooth π := MorphismProperty.of_isPullback hpb inferInstance
  haveI : QuasiCompact π := MorphismProperty.of_isPullback hpb inferInstance
  obtain ⟨z, hz⟩ := field_surjective (K := S.residueField s) π u hπ (p.asFiber x)
  refine ⟨i z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← hi, Scheme.Hom.comp_apply, hz]
  exact p.fiberι_asFiber x

end Q473.FiniteConnected1240
