import Q473StrataTreeN
import Q473StrataSameN

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem genericRebaseProjection21 {k : Type} [Field k] (A : GeometricFamily k)
    [IsIntegral A.B]
    (x : (A.rebase (A.B.fromSpecStalk (genericPoint A.B))).X) :
    A.π (pullback.snd (A.B.fromSpecStalk (genericPoint A.B)) A.π x) = genericPoint A.B ∧
    Function.Bijective
      ((pullback.snd (A.B.fromSpecStalk (genericPoint A.B)) A.π).stalkMap x).hom := by
  let b := A.B.fromSpecStalk (genericPoint A.B)
  constructor
  · have h := genericPullbackPoint A.π ((pullbackSymmetry b A.π).hom x)
    change A.π (((pullbackSymmetry b A.π).hom ≫ pullback.fst A.π b) x) = _ at h
    rw [pullbackSymmetry_hom_comp_fst] at h
    exact h
  · letI : Flat b := flatGenericSpec A.B
    let f := pullback.snd b A.π
    exact ⟨flatStalkInjective f x, f.stalkMap_surjective x⟩

#print axioms genericRebaseProjection21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
