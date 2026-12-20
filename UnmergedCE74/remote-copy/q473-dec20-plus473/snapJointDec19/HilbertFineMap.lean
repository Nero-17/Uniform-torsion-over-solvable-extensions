import HilbertConeCount

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

variable {K : Type} [Field K] {X Y : Scheme.{0}}

/-- The functor of isomorphism classes with all ordered level data retained.
The pullback rule is only needed on field-valued points. -/
structure FineHilbertRepresentation (q : Y ⟶ Spec (.of K)) where
  Family : ∀ {T : Scheme.{0}}, (T ⟶ Spec (.of K)) → Type
  classify : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (.of K)),
    Family t ≃ {g : T ⟶ Y // g ≫ q = t}
  fibre : ∀ {T : Scheme.{0}} {t : T ⟶ Spec (.of K)} {L : Type} [Field L] [Algebra K L],
    Family t → markedPoints t L → Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  naturality : ∀ {T : Scheme.{0}} {t : T ⟶ Spec (.of K)} {L : Type} [Field L] [Algebra K L]
    (F : Family t) (z : markedPoints t L),
    (classify _ (fibre F z)).val = z.val ≫ (classify t F).val

namespace FineHilbertRepresentation

variable {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))

noncomputable def maps (i : U.I₀) : U.X i ⟶ Y :=
  (H.classify _ (families i)).val

theorem maps_base (i : U.I₀) : H.maps U p families i ≫ q = U.f i ≫ p :=
  (H.classify _ (families i)).property

theorem maps_fibre {L : Type} [Field L] [Algebra K L] (a : hilbertChartPoints U p L) :
    hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) a =
      H.classify _ (H.fibre (families a.1) a.2) :=
  Subtype.ext (H.naturality (families a.1) a.2).symm

theorem transport_frames {L R : Type} [Field L] [Algebra K L]
    {n r : ℕ} (D : PresentationCode R n) (c : R → K)
    (W : markedPoints q L → Type) [∀ y, AddCommGroup (W y)] [∀ y, Module L (W y)]
    (embed : ∀ y, (W y ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (code : hilbertChartPoints U p L → Fin D.1 → L)
    (basis : ∀ a : hilbertChartPoints U p L,
      W (H.classify _ (H.fibre (families a.1) a.2)) ≃ₗ[L] (Fin r → L))
    (graph : ∀ a, Joint.relation D.2.2.2 c
      (embed (H.classify _ (H.fibre (families a.1) a.2)) (basis a)) (code a)) :
    ∃ frame : ∀ a : hilbertChartPoints U p L,
        W (hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) a) ≃ₗ[L] (Fin r → L),
      ∀ a, Joint.relation D.2.2.2 c
        (embed (hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) a)
          (frame a)) (code a) := by
  have h (a : hilbertChartPoints U p L) :
      ∃ b : W (hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) a) ≃ₗ[L] (Fin r → L),
        Joint.relation D.2.2.2 c
          (embed (hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) a) b)
          (code a) := by
    rw [H.maps_fibre U p families a]
    exact ⟨basis a,graph a⟩
  exact ⟨fun a => (h a).choose, fun a => (h a).choose_spec⟩

end FineHilbertRepresentation
end Q473Plus.Effect.Payload
