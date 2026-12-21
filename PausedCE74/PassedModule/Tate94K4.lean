import Tate94J4

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

variable {K : Type} [Field K] [NumberField K]
    (e f : ZMod 3 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))

theorem changeRoot94K4 (a : ZMod 3) :
    f.symm (e a) = f.symm (e 1) * a := by
  have h := map_nsmul (e.trans f.symm) a.val (1 : ZMod 3)
  simpa [nsmul_eq_mul, mul_comm] using h

theorem sameMultiplier94K4 (t : Gal K) :
    e.symm (rootAction76E4 t (e 1)) = f.symm (rootAction76E4 t (f 1)) := by
  have hn : f.symm (e 1) ≠ 0 := by
    intro h
    exact one_ne_zero (e.injective ((f.symm.injective (h.trans
      (map_zero f.symm).symm)).trans (map_zero e).symm))
  apply mul_right_cancel₀ hn
  rw [mul_comm (e.symm _), ← changeRoot94K4 e f, e.apply_symm_apply]
  exact root_equiv81 f (rootAction76E4 t) _ (f.apply_symm_apply _).symm (e 1)

theorem twoWeil94K4 {A : AbelianVariety K} (t : Gal K)
    (p q : ↥(division A.Points 3) →+ ↥(division A.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (act : ↥(division A.Points 3) ≃+ ↥(division A.Points 3))
    (hp : ∀ x y, p (act x) (act y) = rootAction76E4 t (p x y))
    (hq : ∀ x y, q (act x) (act y) = rootAction76E4 t (q x y))
    (x y : division A.Points 3) :
    e.symm (p (act x) (act y)) = e.symm (rootAction76E4 t (e 1)) * e.symm (p x y) ∧
    f.symm (q (act x) (act y)) = e.symm (rootAction76E4 t (e 1)) * f.symm (q x y) := by
  constructor
  · rw [hp]
    exact root_equiv81 e (rootAction76E4 t) _ (e.apply_symm_apply _).symm (p x y)
  · rw [hq, sameMultiplier94K4 e f t]
    exact root_equiv81 f (rootAction76E4 t) _ (f.apply_symm_apply _).symm (q x y)

end Q473Plus
