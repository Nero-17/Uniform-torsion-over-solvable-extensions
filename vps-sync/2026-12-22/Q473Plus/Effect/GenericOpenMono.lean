import Q473Plus.Effect.ProperLift
import Q473Plus.Effect.ClosedOverOpen
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
set_option backward.isDefEq.respectTransparency false in
theorem generic_open_mono {E : Type} [Field E] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (CommRingCat.of E)) (U : X.Opens) [Nonempty U] :
    letI := baseField t
    ∃ q : Spec (CommRingCat.of X.functionField) ⟶ U.toScheme,
      Mono q ∧ q ≫ U.ι ≫ t = Spec.map (CommRingCat.ofHom (algebraMap E X.functionField)) := by
  let := baseField t
  have mem : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  obtain ⟨q,hq⟩ := lift_open_field_point (K := X.functionField) U
    (X.fromSpecStalk (genericPoint X)) (by
      have eq : X.fromSpecStalk (genericPoint X) (IsLocalRing.closedPoint X.functionField) = genericPoint X := by
        exact Scheme.fromSpecStalk_closedPoint (x := genericPoint X)
      exact eq.symm ▸ mem)
  refine ⟨q,?_,?_⟩
  · have : Mono (q ≫ U.ι) := by rw [hq]; infer_instance
    exact mono_of_mono q U.ι
  · rw [← Category.assoc,hq]
    exact generic_base_map t
#print axioms generic_open_mono
end Q473Plus.Effect.Degree
