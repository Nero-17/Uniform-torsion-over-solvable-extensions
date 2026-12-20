import HilbertUniversalPull

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {Y E T S : Scheme.{0}} (u : E ⟶ Y) (z : Y ⟶ E) (hz : z ≫ u = 𝟙 Y)

include hz in
theorem hilbertReal24Split (y : S ⟶ Y) :
    ∃ s : S ⟶ pullback u y, s ≫ pullback.snd u y = 𝟙 S ∧
      s ≫ pullback.fst u y = y ≫ z := by
  have h : (y ≫ z) ≫ u = 𝟙 S ≫ y := by
    rw [Category.assoc, hz, Category.comp_id, Category.id_comp]
  exact ⟨pullback.lift (y ≫ z) (𝟙 S) h, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩

include hz in
theorem hilbertReal24DoubleSplit (g : T ⟶ Y) (x : S ⟶ T) :
    ∃ s : S ⟶ pullback (pullback.snd u g) x,
      s ≫ pullback.snd (pullback.snd u g) x = 𝟙 S ∧
      s ≫ pullback.fst (pullback.snd u g) x ≫ pullback.fst u g = (x ≫ g) ≫ z := by
  obtain ⟨e, hf, hs⟩ := FineHilbertRepresentation.universalPull u g x (x ≫ g) rfl
  obtain ⟨s, h₁, h₂⟩ := hilbertReal24Split u z hz (x ≫ g)
  refine ⟨s ≫ e.inv, ?_, ?_⟩
  · rw [← hs, Category.assoc, Iso.inv_hom_id_assoc, h₁]
  · rw [← hf, Category.assoc, Iso.inv_hom_id_assoc, h₂]

end Q473Plus.Effect.Payload
