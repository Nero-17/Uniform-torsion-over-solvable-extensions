import TateGeo136

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (D W₀ : PullbackModel A (residueSpecMap K L))
 
private abbrev evalTarget52 {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (_e : X ≃+ Y) := Y

theorem sameFramePair52 (T) {C : Type*}
    (pair : evalTarget52 (D.eval T) → evalTarget52 (D.eval T) → C) (x y) :
    pair (D.eval T ((compareModel136 D W₀).app T x))
      (D.eval T ((compareModel136 D W₀).app T y)) =
    pair (W₀.eval T x) (W₀.eval T y) := by
  rw [compareModelEval136, compareModelEval136]

theorem sameFrameLeft52 (T) {C : Type*} [Zero C]
    (pair : evalTarget52 (D.eval T) → evalTarget52 (D.eval T) → C)
    (sep : ∀ a, (∀ z, pair a z = 0) → a = 0) (x)
    (h : ∀ y, pair (D.eval T ((compareModel136 D W₀).app T x))
      (D.eval T ((compareModel136 D W₀).app T y)) = 0) : x = 0 := by
  apply (W₀.eval T).injective
  rw [map_zero]
  apply sep
  intro z
  obtain ⟨y, rfl⟩ := (W₀.eval T).surjective z
  exact (sameFramePair52 D W₀ T pair x y).symm.trans (h y)
end Q473Plus
