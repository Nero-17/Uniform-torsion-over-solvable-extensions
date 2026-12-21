import TateGeo144
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {W : AbelianVariety L}
    (D : PullbackModel A (residueSpecMap K L))
    (f : GroundMap W D.variety) (bij : ∀ T, Function.Bijective (f.app T))

noncomputable def comparisonModel145 : PullbackModel A (residueSpecMap K L) where
  variety := W
  eval T := (AddEquiv.ofBijective (f.app T) (bij T)).trans (D.eval T)
  natural := by
    intro S T v x
    change D.eval S (f.app S (W.restrict v x)) = _
    rw [f.natural, D.natural] <;> rfl

theorem comparisonEval145 (T) (x : W.sections T) :
    fiberSections52A1 A W (canonicalArrow144 (comparisonModel145 D f bij)) T x =
      D.eval T (f.app T x) :=
  canonicalEval144 (comparisonModel145 D f bij) T x

theorem comparisonUnique145 (T) (x : W.sections T) :
    (compareModel136 D (comparisonModel145 D f bij)).app T x = f.app T x := by
  apply (D.eval T).injective
  exact compareModelEval136 D (comparisonModel145 D f bij) T x

end Q473Plus.Effect.RankTables
