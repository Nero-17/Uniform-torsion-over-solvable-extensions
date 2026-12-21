import Q473HilbertOverlapAffineRestriction
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X : Scheme.{0}} (U : X.OpenCover.{0})
    (i j : U.I₀) {T : Scheme.{0}} (a : T ⟶ U.X i) (b : T ⟶ U.X j)

theorem hilbertChartClassifyLocal473 {Y : Scheme.{0}} (V : T.OpenCover.{0})
    (g : U.X i ⟶ Y) (k : U.X j ⟶ Y) (h : a ≫ U.f i = b ≫ U.f j)
    (compat : ∀ l : V.I₀, ∀ t : V.X l ⟶ pullback (U.f i) (U.f j),
      t ≫ pullback.fst _ _ = V.f l ≫ a →
      t ≫ pullback.snd _ _ = V.f l ≫ b →
      t ≫ pullback.fst _ _ ≫ g = t ≫ pullback.snd _ _ ≫ k) :
    a ≫ g = b ≫ k := by
  apply V.hom_ext
  intro l
  obtain ⟨t, ⟨ht, hu⟩, _⟩ := hilbertChartLiftBaseChange473 U i j a b h (V.f l)
  have he := compat l t ht hu
  rw [← Category.assoc, ← Category.assoc, ht, hu, Category.assoc, Category.assoc] at he
  exact he

end Q473Plus.Effect.Payload
