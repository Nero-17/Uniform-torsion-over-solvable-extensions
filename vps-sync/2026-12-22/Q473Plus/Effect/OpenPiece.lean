import Q473Plus.Effect.ClosedOverOpen
import Q473Plus.Effect.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K) (U : F.X.Opens)

noncomputable def openPiece : GeometricFamily K where
  X := U.toScheme
  B := F.B
  π := U.ι ≫ F.π
  t := F.t
  base := F.base
  total := U.ι ⁻¹' F.total

theorem sample_openPiece {b : Spec (CommRingCat.of K) ⟶ F.B} (hb : F.valid b)
    {k : ℕ} (e : Fin k ↪ F.points b) (s : Finset (Fin k))
    (inside : ∀ i ∈ s, (e i).val (IsLocalRing.closedPoint K) ∈ U) :
    (F.openPiece U).occurs s.card := by
  choose v hv using fun i : ↥s => lift_open_field_point U (e i.val).val (inside i.val i.property)
  refine (F.openPiece U).sample hb s (fun i => ⟨v i,?_,?_⟩) ?_
  · change v i ≫ U.ι ≫ F.π = b
    rw [← Category.assoc,hv]
    exact (e i.val).property.1
  · change (v i ≫ U.ι) (IsLocalRing.closedPoint K) ∈ F.total
    rw [hv]
    exact (e i.val).property.2
  · intro i j h
    have he : v i = v j := congrArg Subtype.val h
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    rw [← hv i,← hv j,he]

theorem occurs_of_openPiece {k : ℕ} (h : (F.openPiece U).occurs k) : F.occurs k := by
  obtain ⟨b,hb,⟨e⟩⟩ := h
  refine ⟨b,hb,⟨⟨fun i => ⟨(e i).val ≫ U.ι,?_,(e i).property.2⟩,?_⟩⟩⟩
  · exact (Category.assoc (show Spec (CommRingCat.of K) ⟶ U.toScheme from (e i).val) U.ι F.π).trans (e i).property.1
  · intro i j hij
    exact e.injective (Subtype.ext ((cancel_mono U.ι).mp (congrArg Subtype.val hij)))
end Q473Plus.Effect.Payload.GeometricFamily
