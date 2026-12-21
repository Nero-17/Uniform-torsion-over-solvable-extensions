import Tate84G4
import TateGeo7

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))


theorem fixedFrame90H4 (s : Gal L)
    (dual : ↥(division A.Points 3) ≃+
      (↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K))))
    (e : ZMod 3 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (act : ↥(division A.Points 3) ≃+ ↥(division A.Points 3))
    (move : ∀ a, (act a).val = (show Gal K from residueRestriction K L s) • a.val)
    (transport : ∀ d d' : division A.Points 3,
      d'.val = (show Gal K from residueRestriction K L s) • d.val →
      dual d' = ((rootAction76E4 (residueRestriction K L s)).comp (dual d)).comp act.symm.toAddMonoidHom)
    {r : ℕ} (hr : 0 < r)
    (f : (Fin (2*r) → ZMod 3) ≃+ ↥(division U.variety.Points 3))
    (hf : ∀ a, geo7Perm U.variety f s a = a) :
    ∀ z : ↥(rootsOfUnity 3 (AlgebraicClosure K)),
      (show Gal K from residueRestriction K L s).toMonoidHom (z.val : AlgebraicClosure K) =
        (z.val : AlgebraicClosure K) := by
  exact fixedFrame84G4 U U s dual e act move transport hr f f hf hf

end Q473Plus
