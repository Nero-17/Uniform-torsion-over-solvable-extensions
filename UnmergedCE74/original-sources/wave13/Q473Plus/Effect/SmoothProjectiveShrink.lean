import Q473Plus.Effect.SplitDiff
import Q473Plus.Effect.SmoothSplit
import Q473Plus.Effect.ProperShrink
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
theorem stalk_smooth {K L A : Type} [CommRing K] [CommRing L] [CommRing A]
    [IsLocalRing A] (k : IsField K) (l : IsField L) (f : K →+* L) (g : L →+* A)
    (ch : CharZero L) (hf : f.EssFiniteType) (hg : (g.comp f).EssFiniteType)
    (sm : (g.comp f).FormallySmooth) : g.FormallySmooth := by
  let := k.toField
  let := l.toField
  algebraize [f,g,g.comp f]
  have : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨r,h⟩ := Degree.split_differentials K L A
  exact Degree.smooth_of_split_differentials K L A r h

theorem smooth_projective_shrink {X B : Scheme.{0}} [IsIntegral B]
    (π : X ⟶ B) [IsProper π] [LocallyOfFinitePresentation π]
    {K : Type} [Field K] [CharZero K] (t : B ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType t] [Smooth (π ≫ t)] :
    ∃ V : B.Opens, genericPoint B ∈ V ∧ Smooth (π ∣_ V) := by
  apply proper_smooth_shrink
  intro x hx
  have field : IsField (B.presheaf.stalk (π x)) := by
    rw [hx]
    exact Field.toIsField B.functionField
  let := field.toField
  let u : K →+* B.presheaf.stalk (π x) :=
    (t.stalkMap (π x)).hom.comp
      (algebraMap K ((Spec.structureSheaf K).presheaf.stalk (t (π x))))
  have ch : CharZero (B.presheaf.stalk (π x)) := charZero_of_injective_ringHom u.injective
  have h : x ∈ (π ≫ t).smoothLocus := by rw [Scheme.Hom.smoothLocus_eq_top]; trivial
  rw [Scheme.Hom.mem_smoothLocus,Scheme.Hom.stalkMap_comp] at h
  have ft := LocallyOfFiniteType.stalkMap (π ≫ t) x
  rw [Scheme.Hom.stalkMap_comp] at ft
  rw [Scheme.Hom.mem_smoothLocus]
  have fld : IsField ((Spec.structureSheaf K).presheaf.stalk (t (π x))) := by
    let e : K ≃ₐ[K] (Spec.structureSheaf K).presheaf.stalk (t (π x)) :=
      IsLocalization.atUnits _ (t (π x)).asIdeal.primeCompl
        (fun y hy => isUnit_iff_ne_zero.mpr (fun h => hy (by rw [h]; exact Ideal.zero_mem _)))
    exact e.symm.toRingEquiv.isField (Field.toIsField K)
  exact stalk_smooth fld field (t.stalkMap (π x)).hom (π.stalkMap x).hom ch
    (LocallyOfFiniteType.stalkMap t (π x)) ft h
#print axioms smooth_projective_shrink
end Q473Plus.Effect.Payload.GeometricFamily
