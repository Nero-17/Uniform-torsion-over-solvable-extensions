import Q473HilbertAtlasOverlapGlue
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

/-- Only require the interpretation on geometric points of the overlaps. -/
theorem atlasOverlapBaseChange473 {K R : Type} [Field K] {X E Y : Scheme.{0}}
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
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧
      ∀ (S : Scheme.{0}) (s : S ⟶ Spec (.of K)),
        ∃! h : pullback p s ⟶ pullback q s,
          (h ≫ pullback.fst q s = pullback.fst p s ≫ g) ∧
          (h ≫ pullback.snd q s = pullback.snd p s) ∧
          (∀ (T : Scheme.{0}) (a : T ⟶ pullback p s) (i : U.I₀)
            (v : T ⟶ U.X i), a ≫ pullback.fst p s = v ≫ U.f i →
            a ≫ h ≫ pullback.fst q s = v ≫ f i) ∧
          (∀ (T : Scheme.{0}) (i j : U.I₀) (v : T ⟶ U.X i) (w : T ⟶ U.X j),
            v ≫ U.f i = w ≫ U.f j → v ≫ f i = w ≫ f j) ∧
          ∀ (T : Scheme.{0}) (a : T ⟶ pullback p s) (b : T ⟶ pullback q s),
            b ≫ pullback.fst q s = a ≫ pullback.fst p s ≫ g →
            b ≫ pullback.snd q s = a ≫ pullback.snd p s → a ≫ h = b := by
  obtain ⟨g, ⟨hg, hp⟩, uniq⟩ := atlasOverlapGlue473 U p q f mapBase D readback
  refine ⟨g, ⟨hg, hp, ?_⟩, fun k hk => uniq k ⟨hk.1, hk.2.1⟩⟩
  intro S s
  have comm : (pullback.fst p s ≫ g) ≫ q = pullback.snd p s ≫ s := by
    rw [Category.assoc, hp, pullback.condition]
  let h := pullback.lift (pullback.fst p s ≫ g) (pullback.snd p s) comm
  have hf : h ≫ pullback.fst q s = pullback.fst p s ≫ g := pullback.lift_fst _ _ _
  have hs : h ≫ pullback.snd q s = pullback.snd p s := pullback.lift_snd _ _ _
  refine ⟨h, ⟨hf, hs, ?_, ?_, ?_⟩, ?_⟩
  · intro T a i v hv
    rw [hf, ← Category.assoc, hv, Category.assoc, hg]
  · intro T i j v w e
    rw [← hg i, ← hg j, ← Category.assoc, ← Category.assoc, e]
  · intro T a b ef es
    apply pullback.hom_ext
    · rw [Category.assoc, hf, ef]
    · rw [Category.assoc, hs, es]
  · intro k hk
    exact pullback.hom_ext (hk.1.trans hf.symm) (hk.2.1.trans hs.symm)

#print axioms atlasOverlapBaseChange473
end Q473Plus.Effect.Payload
