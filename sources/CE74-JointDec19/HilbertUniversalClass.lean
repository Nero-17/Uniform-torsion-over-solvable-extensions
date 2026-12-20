import HilbertUniversalPull

namespace Q473Plus.Effect.Payload.FineHilbertRepresentation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

variable {K : Type} [Field K] {Y : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q)

noncomputable def universalFamily473 : H.Family q :=
  (H.classify q).symm ⟨𝟙 Y, Category.id_comp q⟩

theorem universalFamily473_class :
    (H.classify q H.universalFamily473).val = 𝟙 Y := by
  simp [universalFamily473]

variable {L : Type} [Field L] [Algebra K L]

theorem universalFamily473_fibre (y : markedPoints q L) :
    H.classify _ (H.fibre H.universalFamily473 y) = y := by
  apply Subtype.ext
  rw [H.naturality, H.universalFamily473_class, Category.comp_id]

theorem universalFamily473_specialize {T : Scheme.{0}} {t : T ⟶ Spec (.of K)}
    (F : H.Family t) (x : markedPoints t L) :
    H.fibre H.universalFamily473
      (⟨x.val ≫ (H.classify t F).val, by
        rw [Category.assoc, (H.classify t F).property, x.property]⟩ : markedPoints q L) =
      H.fibre F x := by
  apply (H.classify _).injective
  rw [H.universalFamily473_fibre]
  exact Subtype.ext (H.naturality F x).symm

theorem universalFamily473_surjective :
    Function.Surjective (fun y : markedPoints q L => H.fibre H.universalFamily473 y) := by
  intro F
  refine ⟨H.classify _ F, (H.classify _).injective ?_⟩
  exact H.universalFamily473_fibre _

theorem universalFamily473_chart {X : Scheme.{0}} (U : X.OpenCover.{0})
    (p : X ⟶ Spec (.of K)) (families : ∀ i, H.Family (U.f i ≫ p))
    (a : hilbertChartPoints U p L) :
    H.fibre H.universalFamily473
      (hilbertLocalValue U p q (H.maps U p families) (H.maps_base U p families) a) =
        H.fibre (families a.1) a.2 := by
  apply (H.classify _).injective
  rw [H.universalFamily473_fibre, H.maps_fibre U p families a]

end Q473Plus.Effect.Payload.FineHilbertRepresentation
