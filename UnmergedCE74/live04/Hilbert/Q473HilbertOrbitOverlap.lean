import ClassBijective
import HilbertFineMap

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

theorem hilbert_orbit_overlap473
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (H : FineHilbertRepresentation q)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid) :
    ∀ i j, pullback.fst (U.f i) (U.f j) ≫ H.maps U p families i =
      pullback.snd (U.f i) (U.f j) ≫ H.maps U p families j := by
  obtain ⟨g, ⟨hg, _⟩, _⟩ := hilbert_real24_class_orbit_glue p q
    (H.maps U p families) (H.maps_base U p families) data valid classes
  intro i j
  rw [← hg i, ← hg j, ← Category.assoc, ← Category.assoc, pullback.condition]

end Q473Plus.Effect.Payload
