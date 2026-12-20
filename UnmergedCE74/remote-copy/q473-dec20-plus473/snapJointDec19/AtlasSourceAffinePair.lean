import AtlasSourceJointSmooth
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000

theorem sourceAffinePair {X B : Scheme.{0}} [Nonempty X] [IsIntegral B]
    (π : X ⟶ B) [Smooth π] :
    ∃ (U : B.Opens) (V : X.Opens),
      IsAffineOpen U ∧ IsAffineOpen V ∧ Nonempty V ∧ V ≤ π ⁻¹ᵁ U ∧
      IsDominant (V.ι ≫ π) ∧ Smooth (V.ι ≫ π) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show π x ∈ (⊤ : B.Opens) from trivial)
  obtain ⟨V,hv,hy,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ π ⁻¹ᵁ U from hx)
  have ne : Nonempty V := ⟨⟨x,hy⟩⟩
  exact ⟨U,V,hu,hv,ne,hle,⟨(V.ι ≫ π).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩,inferInstance⟩

theorem sourceResolveOpen {D X Y B : Scheme.{0}} (p : X ⟶ B) (d : D ⟶ B)
    (j : D ⟶ X) [IsOpenImmersion j] (e : j ≫ p = d)
    (r : Y ⟶ X) [IsIso (pullback.snd r j)] :
    ∃ i : D ⟶ Y, IsOpenImmersion i ∧ i ≫ (r ≫ p) = d := by
  refine ⟨(asIso (pullback.snd r j)).inv ≫ pullback.fst r j, inferInstance, ?_⟩
  rw [Category.assoc, ← Category.assoc (pullback.fst r j), pullback.condition,
    Category.assoc, e, ← Category.assoc]
  simp
#print axioms sourceAffinePair
#print axioms sourceResolveOpen
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
