import HilbertReal24Laws

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {G X S T U : Scheme.{0}} {h : X ⟶ S} {b : T ⟶ S}
    (p : G ⟶ pullback h h) (third : G ⟶ X)

def graphRestrict24 (f : U ⟶ T) (x : Point h b) : Point h (f ≫ b) :=
  ⟨f ≫ x.val, by rw [Category.assoc, x.property]⟩

theorem graphPair24_precomp (f : U ⟶ T) (x y : Point h b) :
    f ≫ pullback.lift x.val y.val (x.property.trans y.property.symm) =
      pullback.lift (graphRestrict24 f x).val (graphRestrict24 f y).val
        ((graphRestrict24 f x).property.trans (graphRestrict24 f y).property.symm) := by
  apply pullback.hom_ext <;> simp [graphRestrict24]

theorem graphTriple24_precomp (f : U ⟶ T) (x y z : Point h b)
    (r : graphTriple24 p third x y z) :
    graphTriple24 p third (graphRestrict24 f x) (graphRestrict24 f y)
      (graphRestrict24 f z) := by
  obtain ⟨u, hu, hz⟩ := r
  refine ⟨f ≫ u, ?_, ?_⟩
  · rw [Category.assoc, hu, graphPair24_precomp]
  · rw [Category.assoc, hz]
    rfl

theorem graphTriple24_local [IsIso p] (cover : T.OpenCover) (x y z : Point h b)
    (r : ∀ i, graphTriple24 p third (graphRestrict24 (cover.f i) x)
      (graphRestrict24 (cover.f i) y) (graphRestrict24 (cover.f i) z)) :
    graphTriple24 p third x y z := by
  let t := pullback.lift x.val y.val (x.property.trans y.property.symm)
  refine ⟨t ≫ inv p, by simp [t], ?_⟩
  apply cover.hom_ext
  intro i
  obtain ⟨u, hu, hz⟩ := r i
  have he : cover.f i ≫ (t ≫ inv p) = u := by
    apply (cancel_mono p).mp
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hu]
    exact graphPair24_precomp (cover.f i) x y
  rw [← Category.assoc, he]
  exact hz

end
end Q473Plus.Effect.Payload.HilbertGroup
