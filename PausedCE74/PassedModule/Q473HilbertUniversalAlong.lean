import Q473HilbertFamilyAlong
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
variable {K : Type} [Field K] {X Y T S : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q)



theorem universalAlong473 {p : X ⟶ Spec (.of K)} (A : H.Family p)
    (g : X ⟶ Y) [IsIso g] (base : g ≫ q = p) (eq : (H.classify p A).val = g)
    (t : T ⟶ Spec (.of K)) (B : H.Family t) :
    ∃! h : T ⟶ X, h ≫ p = t ∧
      (H.classify _ (H.familyAlong473 A h)).val = (H.classify t B).val := by
  have hinv : inv g ≫ p = q := by
    rw [← base, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  refine ⟨(H.classify t B).val ≫ inv g, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, hinv, (H.classify t B).property]
  · rw [H.classifyAlong473, eq, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro h hh
    have he : h ≫ g = (H.classify t B).val := by
      rw [← hh.2, H.classifyAlong473, eq]
    rw [← he, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem universalFibre473 {p : X ⟶ Spec (.of K)} (A : H.Family p)
    (g : X ⟶ Y) [IsIso g] (base : g ≫ q = p) (eq : (H.classify p A).val = g)
    (L : Type) [Field L] [Algebra K L] :
    Function.Bijective (fun z : markedPoints p L => H.fibre A z) := by
  constructor
  · intro z z' h
    apply Subtype.ext
    apply (cancel_mono g).mp
    change H.fibre A z = H.fibre A z' at h
    rw [← eq, ← H.naturality A z, ← H.naturality A z', h]
  · intro B
    obtain ⟨h, ⟨hb, he⟩, _⟩ := H.universalAlong473 A g base eq _ B
    refine ⟨⟨h,hb⟩, ?_⟩
    apply (H.classify _).injective
    apply Subtype.ext
    rw [H.classifyAlong473] at he
    exact (H.naturality A ⟨h,hb⟩).trans he
end Q473Plus.Effect.Payload.FineHilbertRepresentation
