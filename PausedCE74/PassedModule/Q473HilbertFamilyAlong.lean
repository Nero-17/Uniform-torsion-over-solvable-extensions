import HilbertFineMap
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
variable {K : Type} [Field K] {X Y T S : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q)

noncomputable def familyAlong473 {p : X ⟶ Spec (.of K)} (F : H.Family p)
    (a : T ⟶ X) : H.Family (a ≫ p) :=
  (H.classify _).symm ⟨a ≫ (H.classify p F).val, by
    rw [Category.assoc, (H.classify p F).property]⟩

theorem classifyAlong473 {p : X ⟶ Spec (.of K)} (F : H.Family p) (a : T ⟶ X) :
    (H.classify _ (H.familyAlong473 F a)).val = a ≫ (H.classify p F).val := by
  unfold familyAlong473
  rw [Equiv.apply_symm_apply]

theorem alongTwice473 {p : X ⟶ Spec (.of K)} (F : H.Family p) (a : T ⟶ X) (b : S ⟶ T) :
    (H.classify _ (H.familyAlong473 (H.familyAlong473 F a) b)).val =
      (H.classify _ (H.familyAlong473 F (b ≫ a))).val := by
  rw [H.classifyAlong473, H.classifyAlong473, H.classifyAlong473, Category.assoc]

theorem alongFibre473 {p : X ⟶ Spec (.of K)} (F : H.Family p)
    (a : T ⟶ X) {L : Type} [Field L] [Algebra K L]
    (z : markedPoints (a ≫ p) L) :
    H.fibre (H.familyAlong473 F a) z =
      H.fibre F ⟨z.val ≫ a, by rw [Category.assoc]; exact z.property⟩ := by
  apply (H.classify _).injective
  apply Subtype.ext
  rw [H.naturality, H.naturality, H.classifyAlong473]
  exact (Category.assoc _ _ _).symm

theorem glueFamilies473 (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p)) (g : X ⟶ Y)
    (localMaps : ∀ i, U.f i ≫ g = H.maps U p families i) (base : g ≫ q = p) :
    ∃! F : H.Family p, ∀ i, H.familyAlong473 F (U.f i) = families i := by
  let F := (H.classify p).symm ⟨g, base⟩
  have eq : (H.classify p F).val = g := by
    unfold F
    rw [Equiv.apply_symm_apply]
  refine ⟨F, ?_, ?_⟩
  · intro i
    apply (H.classify _).injective
    apply Subtype.ext
    rw [H.classifyAlong473, eq]
    exact localMaps i
  · intro G hg
    apply (H.classify p).injective
    apply Subtype.ext
    rw [eq]
    apply U.hom_ext
    intro i
    rw [← H.classifyAlong473, hg i, localMaps i] <;> rfl
end Q473Plus.Effect.Payload.FineHilbertRepresentation
