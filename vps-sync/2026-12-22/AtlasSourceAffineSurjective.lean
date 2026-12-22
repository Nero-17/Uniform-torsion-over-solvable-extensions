import AtlasSourceAffinePair
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
theorem sourceAffineSurjective {X B : Scheme.{0}} [Nonempty X] [IsIntegral B] [IsAffine B]
    (π : X ⟶ B) [Smooth π] [GeometricallyIntegral π] :
    ∃ (W : B.Opens) (D : Scheme.{0}) (i : D ⟶ X) (d : D ⟶ W.toScheme),
      IsAffineOpen W ∧ Nonempty W ∧ IsAffine D ∧ IsOpenImmersion i ∧
      Surjective d ∧ Smooth d ∧ GeometricallyIntegral d ∧ i ≫ π = d ≫ W.ι := by
  obtain ⟨_,V,_,av,nv,_,dom,sm⟩ := sourceAffinePair π
  have va : IsAffine V.toScheme := av
  let f := V.ι ≫ π
  let R : B.Opens := ⟨Set.range f,f.isOpenMap.isOpen_range⟩
  obtain ⟨v⟩ := nv
  obtain ⟨W,aw,hv,le⟩ := exists_isAffineOpen_mem_and_subset
    (show f v ∈ R from ⟨v,rfl⟩)
  have wa : IsAffine W.toScheme := aw
  have sur := sourceShrinkSurjective f W le
  have da := isAffine_of_isAffineHom (pullback.snd f W.ι)
  let i := pullback.fst f W.ι ≫ V.ι
  let d := pullback.snd f W.ι
  have e : i ≫ π = d ≫ W.ι := by
    rw [show i = pullback.fst f W.ι ≫ V.ι from rfl,Category.assoc]
    exact pullback.condition
  exact ⟨W,_,i,d,aw,⟨⟨_,hv⟩⟩,da,inferInstance,sur,inferInstance,
    Q473Open.open_square i π d W.ι e,e⟩
#print axioms sourceAffineSurjective
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
