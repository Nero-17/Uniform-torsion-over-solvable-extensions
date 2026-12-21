import Q473Plus.Effect.RelativeSmooth
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {X B : Scheme.{0}} [IsIntegral B]
    (π : X ⟶ B) [IsProper π] [LocallyOfFinitePresentation π]
theorem proper_smooth_shrink
    (good : ∀ x : X, π x = genericPoint B → x ∈ π.smoothLocus) :
    ∃ V : B.Opens, genericPoint B ∈ V ∧ Smooth (π ∣_ V) := by
  have h := π.isClosedMap _ π.smoothLocus.isOpen.isClosed_compl
  let V : B.Opens := ⟨_,h.isOpen_compl⟩
  refine ⟨V,?_,?_⟩
  · rintro ⟨x,hx,e⟩
    exact hx (good x e)
  have le : π ⁻¹ᵁ V ≤ π.smoothLocus := by
    intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩
  have hs : Smooth ((π ⁻¹ᵁ V).ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => le x.property)
  rw [← morphismRestrict_ι π V] at hs
  let f := π ∣_ V
  have : f = (asIso (Limits.pullback.fst (f ≫ V.ι) V.ι)).inv ≫ Limits.pullback.snd (f ≫ V.ι) V.ι := by
    simp [← cancel_mono V.ι, Limits.pullback.condition]
  change Smooth f
  rw [this]
  infer_instance
#print axioms proper_smooth_shrink
end Q473Plus.Effect.Payload.GeometricFamily
