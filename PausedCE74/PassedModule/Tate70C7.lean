import B7

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables
open Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4) (p n : ℕ)
  (b : ↥(division A.Points (p^(n+1))) →+
    ↥(division B.Points (p^(n+1))) →+ Additive (rootsOfUnity (p^(n+1)) L))

theorem lowEval70C7 (x y : ↥(division W.variety.Points (p^(n+1)))) :
    geo89Incl L (p^n) (rootDown91 p n (geo72Pair P W (p^(n+1)) b x y)) =
      geo89Incl L (p^(n+1)) (geo72Pair P W (p^(n+1)) b x
        (incl66B7 W.variety.Points p n (down76 p n y))) := by
  rw [link66B7]
  let f := AddMonoidHom.mk' (geo72Pair P W (p^(n+1)) b x)
    (geo72Pair_add_right P W (p^(n+1)) b x)
  change _ = geo89Incl L (p^(n+1)) (f (p • y))
  rw [map_nsmul, map_nsmul]
  rfl

theorem lowEvalLeft70C7 (x y : ↥(division W.variety.Points (p^(n+1)))) :
    geo89Incl L (p^n) (rootDown91 p n (geo72Pair P W (p^(n+1)) b x y)) =
      geo89Incl L (p^(n+1)) (geo72Pair P W (p^(n+1)) b
        (incl66B7 W.variety.Points p n (down76 p n x)) y) := by
  rw [link66B7]
  let f := AddMonoidHom.mk' (fun z => geo72Pair P W (p^(n+1)) b z y)
    (fun z t => geo72Pair_add_left P W (p^(n+1)) b z t y)
  change _ = geo89Incl L (p^(n+1)) (f (p • x))
  rw [map_nsmul, map_nsmul]
  rfl

theorem liftIndependent70C7 (x x' y y' : ↥(division W.variety.Points (p^(n+1))))
    (hx : down76 p n x = down76 p n x') (hy : down76 p n y = down76 p n y') :
    rootDown91 p n (geo72Pair P W (p^(n+1)) b x y) =
      rootDown91 p n (geo72Pair P W (p^(n+1)) b x' y') := by
  apply geo89Incl_injective (L := L) (p^n)
  trans geo89Incl L (p^n) (rootDown91 p n (geo72Pair P W (p^(n+1)) b x' y))
  · rw [lowEvalLeft70C7, lowEvalLeft70C7, hx]
  · rw [lowEval70C7, lowEval70C7, hy]

end Q473Plus
