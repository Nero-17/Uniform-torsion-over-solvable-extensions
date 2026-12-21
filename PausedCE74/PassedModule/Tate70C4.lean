import B4
import TateGeo7

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A B : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    (V : PullbackModel B (residueSpecMap K L))

theorem evalFrame70C4 (s : Gal L)
    (dual : ↥(division B.Points 3) ≃+
      (↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K))))
    (e : ZMod 3 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (σ : Additive (rootsOfUnity 3 (AlgebraicClosure K)) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (act : ↥(division A.Points 3) ≃+ ↥(division A.Points 3))
    (move : ∀ a, (act a).val = (show Gal K from residueRestriction K L s) • a.val)
    (cov : ∀ d d' : division B.Points 3,
      d'.val = (show Gal K from residueRestriction K L s) • d.val →
      (dual d').comp act.toAddMonoidHom = σ.comp (dual d))
    {H J : Type} [AddCommGroup H] [AddCommGroup J]
    (f : H ≃+ ↥(division U.variety.Points 3)) (g : J ≃+ ↥(division V.variety.Points 3))
    (v : H) (w : J) :
    e.symm (dual (residueLevel138 V 3 (g (geo7Perm V.variety g s w)))
      (residueLevel138 U 3 (f (geo7Perm U.variety f s v)))) =
    e.symm (σ (e 1)) * e.symm (dual (residueLevel138 V 3 (g w))
      (residueLevel138 U 3 (f v))) := by
  have h : ∀ (a a' : division A.Points 3) (d d' : division B.Points 3),
      a'.val = (show Gal K from residueRestriction K L s) • a.val →
      d'.val = (show Gal K from residueRestriction K L s) • d.val →
      dual d' a' = σ (dual d a) := by
    intro a a' d d' ha hd
    rw [show a' = act a from Subtype.ext (ha.trans (move a).symm)]
    exact DFunLike.congr_fun (cov d d' hd) a
  exact residuePairCoordinatesB4 V U s dual.toAddMonoidHom e σ (fun d d' a a' hd ha => h a a' d d' ha hd)
    (g w) (g (geo7Perm V.variety g s w)) (f v) (f (geo7Perm U.variety f s v))
    (by rw [geo7_apply]) (by rw [geo7_apply])

end Q473Plus

