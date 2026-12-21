import Legendre473RefinedSpecPoint
import Legendre473RefinedFourSchemeCover

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def refinedBasicMap473 (d z : sumPairRing) :=
  Spec.map (CommRingCat.ofHom (algebraMap sumPairRing
    (Localization.Away (inverseRefinedDen d z))))

theorem refined_two_stage_image473 (d z : sumPairRing) :
    Set.range (refinedSpecSecond d z ≫ refinedSpecFirst d) =
      Set.range (refinedBasicMap473 d z) := by
  obtain ⟨e, he⟩ := refinedIsoExists d z
  let k := CommRingCat.ofHom (algebraMap sumPairRing
    (Localization.Away (inverseRefinedDen d z)))
  let r : CommRingCat.of sumPairRing ⟶ CommRingCat.of (refinedSecondRing d z) := CommRingCat.ofHom
    ((refinedSecondMap d z).comp (refinedFirstMap d)).toRingHom
  let a : CommRingCat.of (refinedSecondRing d z) ⟶ CommRingCat.of (Localization.Away (inverseRefinedDen d z)) := CommRingCat.ofHom e.toAlgHom.toRingHom
  let b : CommRingCat.of (Localization.Away (inverseRefinedDen d z)) ⟶ CommRingCat.of (refinedSecondRing d z) := CommRingCat.ofHom e.symm.toAlgHom.toRingHom
  have ha : r ≫ a = k := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact he
  have hb : k ≫ b = r := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (congrArg e.symm (he x).symm).trans (e.symm_apply_apply _)
  rw [refinedSpecComposite]
  change Set.range (Spec.map r) = Set.range (Spec.map k)
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨Spec.map b x, ?_⟩
    change (Spec.map b ≫ Spec.map k) x = _
    rw [← Spec.map_comp, hb]
  · rintro _ ⟨x, rfl⟩
    refine ⟨Spec.map a x, ?_⟩
    change (Spec.map a ≫ Spec.map r) x = _
    rw [← Spec.map_comp, ha]

theorem refined_actual_lift473 {L : Type} [Field L] [Algebra ℚ L]
    (f : sumPairRing →ₐ[ℚ] L) (d z : sumPairRing)
    (hu : IsUnit (f (inverseRefinedDen d z))) :
    ∃! u : Spec (.of L) ⟶ Spec (.of (refinedSecondRing d z)),
      u ≫ (refinedSpecSecond d z ≫ refinedSpecFirst d) =
        Spec.map (CommRingCat.ofHom f.toRingHom) := by
  obtain ⟨g, hg⟩ := refinedIsoPoint f d z hu
  have hf : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ refinedBasicMap473 d z =
      Spec.map (CommRingCat.ofHom f.toRingHom) := by
    unfold refinedBasicMap473
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact hg
  let j := refinedSpecSecond d z ≫ refinedSpecFirst d
  let x : Spec (.of L) ⟶ Spec (.of sumPairRing) := Spec.map (CommRingCat.ofHom f.toRingHom)
  have hr : Set.range x ⊆ Set.range j := by
    unfold j x
    rw [refined_two_stage_image473, ← hf]
    rintro _ ⟨t, rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom g.toRingHom) t, rfl⟩
  refine ⟨IsOpenImmersion.lift j x hr, IsOpenImmersion.lift_fac j x hr, ?_⟩
  intro u h
  apply (cancel_mono j).mp
  exact h.trans (IsOpenImmersion.lift_fac j x hr).symm

end Q473.Legendre473
