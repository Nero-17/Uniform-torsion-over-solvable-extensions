import Q473HilbertPullClass
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {X Y T : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) {p : X ⟶ Spec (.of K)} {t : T ⟶ Spec (.of K)}
theorem identityBase473 (A : H.Family p) (a : T ⟶ X) (ha : a ≫ p = t) :
    H.pullClass473 ((H.classify q).symm ⟨𝟙 Y, Category.id_comp q⟩) (a ≫ (H.classify p A).val)
      (by rw [Category.assoc, (H.classify p A).property, ha] : (a ≫ (H.classify p A).val) ≫ q = t) = H.pullClass473 A a ha := by
  apply (H.classify t).injective
  apply Subtype.ext
  rw [H.pullClass473_val, H.pullClass473_val, Equiv.apply_symm_apply]
  exact Category.comp_id _
theorem identityAtlasBase473 (U : X.OpenCover.{0}) (families : ∀ i, H.Family (U.f i ≫ p))
    (g : X ⟶ Y) (hg : ∀ i, U.f i ≫ g = H.maps U p families i) (i : U.I₀)
    (a : T ⟶ U.X i) (ha : a ≫ U.f i ≫ p = t) :
    (H.classify t (H.pullClass473 (families i) a ha)).val = (a ≫ U.f i) ≫ g := by
  rw [H.pullClass473_val, Category.assoc, hg i]
  rfl
end Q473Plus.Effect.Payload.FineHilbertRepresentation
