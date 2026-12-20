import Q473HilbertAtlasOverlapGlue

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

/-- Only require the interpretation on geometric points of the overlaps. -/
theorem atlasOverlapAllChartPoints473 {K R : Type} [Field K] {X E Y : Scheme.{0}}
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
        (z ≫ pullback.snd (U.f i) (U.f j)) ≫ f j)
    : ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F]
        (hilbert : (Spec (.of F) ⟶ Y) → Polynomial ℚ) (P : Polynomial ℚ),
        (∀ i (x : Spec (.of F) ⟶ U.X i), hilbert (x ≫ f i) = P) →
        ∀ i (x : Spec (.of F) ⟶ U.X i), hilbert ((x ≫ U.f i) ≫ g) = P := by
  obtain ⟨g, ⟨hg, hp⟩, uniq⟩ := atlasOverlapGlue473 U p q f mapBase D readback
  refine ⟨g, ⟨hg, hp, ?_⟩, fun h hh => uniq h ⟨hh.1, hh.2.1⟩⟩
  intro F _ _ hilbert P chartPoly i x
  rw [Category.assoc, hg]
  exact chartPoly i x
end Q473Plus.Effect.Payload
