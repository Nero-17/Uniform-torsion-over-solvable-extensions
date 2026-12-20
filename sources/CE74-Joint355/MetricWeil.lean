import Q473Plus.Effect.LevelConjugation

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem fixed_weil_adjoint {K E G D W : Type} [Field K] [Ring E] [StarRing E]
    [AddCommGroup G] [AddCommGroup W] {N : ℕ}
    (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (t : ↥(division X.Points N) ≃+ G × G)
    (polar : X.Points ≃ D) (dual : E → D → D)
    (dualAdj : ∀ f x, polar ((identify (star f)).val x) = dual f (polar x))
    (base : G × G →+ G × G →+ W)
    (pair : X.Points → D → W)
    (induced : ∀ x y : ↥(division X.Points N),
      base (t x) (t y) = pair x.val (polar y.val))
    (functorial : ∀ f (x y : ↥(division X.Points N)),
      pair ((identify f).val x.val) (polar y.val) =
        pair x.val (dual f (polar y.val))) :
    ∀ f x y, base (levelAction X identify t f x) y =
      base x (levelAction X identify t (star f) y) := by
  intro f x y
  obtain ⟨v,rfl⟩ := t.surjective x
  obtain ⟨w,rfl⟩ := t.surjective y
  have left := induced (t.symm (levelAction X identify t f (t v))) w
  have right := induced v (t.symm (levelAction X identify t (star f) (t w)))
  rw [AddEquiv.apply_symm_apply, levelAction_apply] at left right
  rw [left, right, dualAdj, functorial]

end Q473Plus.Effect.RankTables
