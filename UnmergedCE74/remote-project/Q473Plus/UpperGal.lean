import Mathlib
open AlgebraicGeometry CategoryTheory
namespace Q473Plus
variable {U S : Scheme.{0}} (t : U ⟶ S) {E K : Type} [Field E] [Field K] [Algebra E K]
    (x : Spec (CommRingCat.of E) ⟶ S)
noncomputable section
abbrev upperFiber (K : Type) [Field K] [Algebra E K] :=
  {z : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ U //
    z ≫ t = Spec.map (CommRingCat.ofHom ((algebraMap K (AlgebraicClosure K)).comp
      (algebraMap E K))) ≫ x}

def upperGalMap (s : Field.absoluteGaloisGroup K) (z : upperFiber t x K) :
    upperFiber t x K := by
  refine ⟨Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫ z.val,?_⟩
  rw [Category.assoc,z.property,← Spec.map_comp_assoc]
  have h : CommRingCat.ofHom ((algebraMap K (AlgebraicClosure K)).comp (algebraMap E K)) ≫
      CommRingCat.ofHom s.toRingEquiv.toRingHom =
      CommRingCat.ofHom ((algebraMap K (AlgebraicClosure K)).comp (algebraMap E K)) :=
    CommRingCat.hom_ext (RingHom.ext fun r => s.commutes (algebraMap E K r))
  rw [h]

instance upperGalAction : MulAction (Field.absoluteGaloisGroup K) (upperFiber t x K) where
  smul := upperGalMap t x
  one_smul z := by
    apply Subtype.ext
    change Spec.map (𝟙 (CommRingCat.of (AlgebraicClosure K))) ≫ z.val = z.val
    rw [Spec.map_id,Category.id_comp]
  mul_smul s u z := by
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom u.toRingEquiv.toRingHom ≫
      CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫ z.val =
      Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom u.toRingEquiv.toRingHom) ≫ z.val
    rw [Spec.map_comp_assoc]

theorem upperGalAction_val (s : Field.absoluteGaloisGroup K) (z : upperFiber t x K) :
    (s • z).val = Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫ z.val := rfl
end
end Q473Plus

