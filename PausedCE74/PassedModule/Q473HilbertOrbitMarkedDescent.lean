import Q473HilbertOrbitOverlap
import HilbertGlue

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

theorem hilbert_orbit_marked_descent473
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (H : FineHilbertRepresentation q)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid)
    {A : Scheme.{0}} (h : A ⟶ Y) (zero : Y ⟶ A) (hz : zero ≫ h = 𝟙 Y)
    (m : ∀ i, Option (Fin r) → (U.X i ⟶ A))
    (hOver : ∀ i k, m i k ≫ h = H.maps U p families i)
    (origin : ∀ i, m i none = H.maps U p families i ≫ zero)
    (compat : ∀ i j (k : Fin r), pullback.fst (U.f i) (U.f j) ≫ m i (some k) =
      pullback.snd (U.f i) (U.f j) ≫ m j (some k)) :
    ∃! g : X ⟶ Y, ((∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p) ∧
      ∃! M : Option (Fin r) → (X ⟶ A),
        (∀ i k, U.f i ≫ M k = m i k) ∧ (∀ k, M k ≫ h = g) ∧ M none = g ≫ zero := by
  have agree := hilbert_orbit_overlap473 p q H families data valid classes
  obtain ⟨g, hg, uniq⟩ := hilbert_glue_over U p q (H.maps U p families) agree
    (H.maps_base U p families)
  refine ⟨g, ⟨hg, ?_⟩, fun g' hg' => uniq g' hg'.1⟩
  have sections : ∀ k : Fin r, ∃ f : X ⟶ A,
      (∀ i, U.f i ≫ f = m i (some k)) ∧ f ≫ h = g := by
    intro k
    exact (hilbert_glue_over U g h (fun i => m i (some k))
      (fun i j => compat i j k)
      (fun i => (hOver i (some k)).trans (hg.1 i).symm)).exists
  choose f hf using sections
  let M : Option (Fin r) → (X ⟶ A) := fun k => Option.elim k (g ≫ zero) f
  have localEq : ∀ i k, U.f i ≫ M k = m i k := by
    intro i k
    cases k with
    | none =>
      change U.f i ≫ g ≫ zero = m i none
      rw [← Category.assoc, hg.1 i, origin]
    | some k => exact (hf k).1 i
  refine ⟨M, ⟨localEq, ?_, rfl⟩, ?_⟩
  · intro k
    cases k with
    | none =>
      change (g ≫ zero) ≫ h = g
      rw [Category.assoc, hz, Category.comp_id]
    | some k => exact (hf k).2
  · intro M' hM
    funext k
    apply U.hom_ext
    intro i
    exact (hM.1 i k).trans (localEq i k).symm

#print axioms hilbert_orbit_marked_descent473
end Q473Plus.Effect.Payload
