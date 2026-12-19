import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.FieldTheory.IsAlgClosed.Basic

open AlgebraicGeometry CategoryTheory

namespace Q473.CountBridge

universe u

/-- Over an algebraically closed field every point of a finite scheme is
rational. The residue field section exists even for a nonreduced scheme. -/
theorem exists_section_through_point {L : Type u} [Field L] [IsAlgClosed L]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of L)) [IsFinite p] (z : P) :
    ∃ s : Spec (CommRingCat.of L) ⟶ P, s ≫ p = 𝟙 _ ∧ z ∈ Set.range s := by
  have hArt : IsLocallyArtinian P := .of_locallyQuasiFinite p
  have hclosed : IsClosedImmersion (P.fromSpecResidueField z) :=
    .of_isPreimmersion _ (isClosed_discrete _)
  have hfin : IsFinite (P.fromSpecResidueField z) :=
    (IsClosedImmersion.iff_isFinite_and_mono _).mp hclosed |>.1
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (P.fromSpecResidueField z ≫ p)
  have h : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp (by rw [hφ]; infer_instance)
  let e : L ≃+* P.residueField z :=
    RingEquiv.ofBijective φ.hom (IsAlgClosed.ringHom_bijective_of_isIntegral
      (k := L) φ.hom h.to_isIntegral)
  refine ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ P.fromSpecResidueField z, ?_, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_id]
    apply congrArg (fun g : CommRingCat.of L ⟶ CommRingCat.of L => Spec.map g)
    ext x
    exact e.symm_apply_apply x
  · exact ⟨Classical.arbitrary (Spec (CommRingCat.of L)),
      Scheme.fromSpecResidueField_apply z _⟩

end Q473.CountBridge
