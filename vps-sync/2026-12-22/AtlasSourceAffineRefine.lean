import AtlasSourceAffineSurjective
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
theorem sourceAffineRefine {X B : Scheme.{0}} [IsIntegral B]
    (π : X ⟶ B) [Smooth π] [GeometricallyIntegral π] :
    ∃ (W D : Scheme.{0}) (v : W ⟶ B) (i : D ⟶ X) (d : D ⟶ W),
      IsAffine W ∧ Nonempty W ∧ IsOpenImmersion v ∧ IsAffine D ∧ IsOpenImmersion i ∧
      Surjective d ∧ Smooth d ∧ GeometricallyIntegral d ∧ i ≫ π = d ≫ v := by
  obtain ⟨U,au,hu,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint B ∈ (⊤ : B.Opens) from trivial)
  have ne : Nonempty U := ⟨⟨_,hu⟩⟩
  have ua : IsAffine U.toScheme := au
  have ib : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have nx : Nonempty ↥(pullback π U.ι) := (pullback.snd π U.ι).surjective.nonempty
  obtain ⟨W,D,i,d,aw,nw,ad,oi,sur,sm,gi,e⟩ := sourceAffineSurjective (pullback.snd π U.ι)
  refine ⟨W.toScheme,D,W.ι ≫ U.ι,i ≫ pullback.fst π U.ι,d,aw,nw,inferInstance,ad,
    inferInstance,sur,sm,gi,?_⟩
  rw [Category.assoc,pullback.condition,← Category.assoc,e,Category.assoc]
#print axioms sourceAffineRefine
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
