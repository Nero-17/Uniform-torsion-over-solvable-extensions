import Q473Plus.Effect.FieldSearch
import Mathlib.AlgebraicGeometry.Birational.Dominant
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] AtlasField.fieldL AtlasField.extensions AtlasField.numberL
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {solver : Input × ℤ →. Cut}
theorem AtlasField.of_rational_map (D : AtlasField K Ω solver) (a : Ranked K) (n : ℕ)
    [GeometricallyIrreducible (a.family.powers.q n ≫ a.family.t)]
    {q : ℕ} {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of D.L))
    (g : X ⟶ projective (Fin q)) [IsClosedImmersion (prod.lift π g)]
    [Smooth π] [IsProper π] [GeometricallyIrreducible π]
    {dim : ℕ} (dimension : topologicalKrullDim X = dim) (hd : 0 < dim)
    (general : ∃ B, fixedCanonical π B ∧ ratioDimension π B = dim)
    (f : (pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K D.L)))).RationalMap X)
    [f.IsDominant] [f.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K D.L)))) π] :
    D.dominates a n := by
  obtain ⟨B,can,big⟩ := general
  obtain ⟨p,hp,eq⟩ := Scheme.RationalMap.IsOver.exists_partialMap_over (f := f)
    (sX := pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K D.L)))) (sY := π)
  have dom : IsDominant p.hom := p.isDominant_toRationalMap_iff.mp (eq.symm ▸ ‹f.IsDominant›)
  refine ⟨q,X,‹_›,π,g,‹_›,‹_›,‹_›,‹_›,B,dim,can,dimension,hd,big,_,rfl,?_,_,
    ?_,p.domain.ι,p.hom,inferInstance,dom,p.over _ π⟩
  · infer_instance
  · exact p.dense_domain.nonempty.to_subtype
#print axioms AtlasField.of_rational_map
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
