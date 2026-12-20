import Q473HilbertAtlasOverlap

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

/-- Only require the interpretation on geometric points of the overlaps. -/
theorem atlasOverlapGlue473 {K R : Type} [Field K] {X E Y : Scheme.{0}}
    {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {u : E ⟶ X} (U : X.OpenCover.{0}) [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (D : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (readback : ∀ (F : Type) [Field F] [IsAlgClosed F] (i j : U.I₀)
      (z : Spec (.of F) ⟶ pullback (U.f i) (U.f j)),
      Query.holds (D F).c orbit (Sum.elim
        ((D F).read i (z ≫ pullback.fst (U.f i) (U.f j)))
        ((D F).read j (z ≫ pullback.snd (U.f i) (U.f j)))) →
      (z ≫ pullback.fst (U.f i) (U.f j)) ≫ f i =
        (z ≫ pullback.snd (U.f i) (U.f j)) ≫ f j) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p := by
  refine hilbert_glue_over U p q f ?_ mapBase
  intro i j
  letI := hilbert_overlap_reduced U i j
  refine hilbertPointEquality q _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, mapBase, mapBase, ← Category.assoc,
      pullback.condition, Category.assoc]
  · intro F _ _ z
    rw [← Category.assoc, ← Category.assoc]
    exact readback F i j z ((D F).atlasOverlap473 i j z)

end Q473Plus.Effect.Payload
