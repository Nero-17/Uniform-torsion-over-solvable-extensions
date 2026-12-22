import Q473Plus.Effect.BaseChangeRank
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData
variable {K : Type} [Field K] (F : GeometricFamily K) (S : TopologicalSpace.Closeds F.X)

noncomputable def closedPiece : GeometricFamily K where
  X := (vanishingIdeal S).subscheme
  B := F.B
  π := (vanishingIdeal S).subschemeι ≫ F.π
  t := F.t
  base := F.base
  total := (vanishingIdeal S).subschemeι ⁻¹' F.total

theorem closedPieceReduced : AlgebraicGeometry.IsReduced (F.closedPiece S).X :=
  vanishingSubscheme_reduced S

variable {b : Spec (CommRingCat.of K) ⟶ F.B}

noncomputable def closedPieceEmbedding {A : Type*} (e : A ↪ F.points b)
    (inside : ∀ i, (e i).val (IsLocalRing.closedPoint K) ∈ S) :
    A ↪ (F.closedPiece S).points b := by
  have lifts (i : A) := closedPoint_lift (vanishingIdeal S).subschemeι (e i).val (by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    exact inside i)
  choose c hc using lifts
  refine ⟨fun i => ⟨c i, ?_, ?_⟩, ?_⟩
  · change c i ≫ (vanishingIdeal S).subschemeι ≫ F.π = b
    rw [← Category.assoc, hc i]
    exact (e i).property.1
  · change (c i ≫ (vanishingIdeal S).subschemeι) (IsLocalRing.closedPoint K) ∈ F.total
    rw [hc i]
    exact (e i).property.2
  · intro i j h
    have eq : c i = c j := congrArg Subtype.val h
    apply e.injective
    apply Subtype.ext
    rw [← hc i, ← hc j, eq]

theorem closedPieceOccurs (hb : F.valid b) {k : ℕ} (e : Fin k ↪ F.points b)
    (inside : ∀ i, (e i).val (IsLocalRing.closedPoint K) ∈ S) :
    (F.closedPiece S).occurs k :=
  ⟨b, hb, ⟨F.closedPieceEmbedding S e inside⟩⟩
#print axioms closedPieceOccurs
#print axioms closedPieceReduced

theorem sample_closedPiece (hb : F.valid b) {k : ℕ} (e : Fin k ↪ F.points b)
    (s : Finset (Fin k))
    (inside : ∀ i ∈ s, (e i).val (IsLocalRing.closedPoint K) ∈ S) :
    (F.closedPiece S).occurs s.card := by
  let j : ↥s ↪ F.points b := ⟨fun i => e i.val, e.injective.comp Subtype.val_injective⟩
  let t := F.closedPieceEmbedding S j (fun i => inside i.val i.property)
  exact (F.closedPiece S).sample (b := b) hb s t t.injective
#print axioms sample_closedPiece
end Q473Plus.Effect.Payload.GeometricFamily
