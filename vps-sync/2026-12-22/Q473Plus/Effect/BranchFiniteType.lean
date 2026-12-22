import Q473Plus.Effect.OpenImage
import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily
open AlgebraicGeometry CategoryTheory
variable {k : Type} [Field k] (F : GeometricFamily k) [LocallyOfFiniteType F.t]
    (U : F.X.Opens) (V : F.B.Opens) (e : U ≤ F.π ⁻¹ᵁ V)
    {R : CommRingCat.{0}} (i : (F.openImage U V e).B ≅ Spec R) (q : Polynomial R)

theorem branch_finite_type :
    let J := Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot q))) ≫ i.inv
    LocallyOfFiniteType (J ≫ (F.openImage U V e).t) ∧
      ∀ W : (Spec (CommRingCat.of (AdjoinRoot q))).Opens,
        LocallyOfFiniteType (W.ι ≫ J ≫ (F.openImage U V e).t) := by
  have ft : LocallyOfFiniteType (F.openImage U V e).t :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ F.t))
  have atype : Algebra.FiniteType R (AdjoinRoot q) := inferInstance
  have jt : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot q)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr atype
  exact ⟨inferInstance,fun W => inferInstance⟩
#print axioms branch_finite_type
end Q473Plus.Effect.Payload.GeometricFamily
