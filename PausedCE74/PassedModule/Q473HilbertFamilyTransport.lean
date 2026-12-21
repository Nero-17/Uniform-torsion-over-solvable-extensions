import Q473HilbertFamilyAlong
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
variable {K : Type} [Field K] {X Y T S : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q)


noncomputable def atlasClassify473 {p : X ⟶ Spec (.of K)} (g : X ⟶ Y) [IsIso g]
    (hg : g ≫ q = p) (t : T ⟶ Spec (.of K)) :
    H.Family t ≃ {a : T ⟶ X // a ≫ p = t} :=
  (H.classify t).trans {
    toFun := fun f => ⟨f.val ≫ inv g, by
      rw [← hg, Category.assoc, IsIso.inv_hom_id_assoc, f.property]⟩
    invFun := fun a => ⟨a.val ≫ g, by rw [Category.assoc, hg, a.property]⟩
    left_inv := fun f => Subtype.ext (by
      change (f.val ≫ inv g) ≫ g = f.val
      simp)
    right_inv := fun a => Subtype.ext (by
      change (a.val ≫ g) ≫ inv g = a.val
      simp) }

theorem atlasClassifyAlong473 {p : X ⟶ Spec (.of K)} (g : X ⟶ Y) [IsIso g]
    (hg : g ≫ q = p) {t : T ⟶ Spec (.of K)} (F : H.Family t) (a : S ⟶ T) :
    (H.atlasClassify473 g hg _ (H.familyAlong473 F a)).val =
      a ≫ (H.atlasClassify473 g hg t F).val := by
  change (H.classify _ (H.familyAlong473 F a)).val ≫ inv g =
    a ≫ (H.classify t F).val ≫ inv g
  rw [H.classifyAlong473, Category.assoc]

theorem atlasClassifyChart473 (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p)) (g : X ⟶ Y) [IsIso g]
    (hg : g ≫ q = p) (localMaps : ∀ i, U.f i ≫ g = H.maps U p families i) (i : U.I₀) :
    (H.atlasClassify473 g hg _ (families i)).val = U.f i := by
  change H.maps U p families i ≫ inv g = U.f i
  rw [← localMaps i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
end Q473Plus.Effect.Payload.FineHilbertRepresentation
