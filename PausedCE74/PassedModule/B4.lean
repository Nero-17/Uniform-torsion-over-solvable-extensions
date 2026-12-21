import TateGeo138
import TateGeo81

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A B : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    (V : PullbackModel B (residueSpecMap K L))

theorem residueMoveB4 {m : ℕ} (s : Gal L) (x y : division U.variety.Points m)
    (h : y.val = s • x.val) :
    (residueLevel138 U m y).val =
      (show Gal K from residueRestriction K L s) • (residueLevel138 U m x).val := by
  change residuePointEquiv U y.val =
    (show Gal K from residueRestriction K L s) • residuePointEquiv U x.val
  rw [h, residuePointEquiv_smul]

theorem residuePairCoordinatesB4 {m : ℕ} [NeZero m] (s : Gal L)
    (b : ↥(division A.Points m) →+ ↥(division B.Points m) →+
      Additive (rootsOfUnity m (AlgebraicClosure K)))
    (e : ZMod m ≃+ Additive (rootsOfUnity m (AlgebraicClosure K)))
    (σ : Additive (rootsOfUnity m (AlgebraicClosure K)) →+
      Additive (rootsOfUnity m (AlgebraicClosure K)))
    (h : ∀ (a a' : division A.Points m) (d d' : division B.Points m),
      a'.val = (show Gal K from residueRestriction K L s) • a.val →
      d'.val = (show Gal K from residueRestriction K L s) • d.val →
      b a' d' = σ (b a d))
    (x x' : division U.variety.Points m) (y y' : division V.variety.Points m)
    (hx : x'.val = s • x.val) (hy : y'.val = s • y.val) :
    e.symm (b (residueLevel138 U m x') (residueLevel138 V m y')) =
      e.symm (σ (e 1)) * e.symm (b (residueLevel138 U m x) (residueLevel138 V m y)) := by
  rw [h _ _ _ _ (residueMoveB4 U s x x' hx) (residueMoveB4 V s y y' hy)]
  exact root_equiv81 e σ (e.symm (σ (e 1))) (e.apply_symm_apply _).symm _

end Q473Plus
