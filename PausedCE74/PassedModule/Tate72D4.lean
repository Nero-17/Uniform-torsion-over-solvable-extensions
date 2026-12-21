import Tate70C4
import TateGeo7

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A B : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    (V : PullbackModel B (residueSpecMap K L))

theorem dualFrame72D4 (s : Gal L)
    (dual : ↥(division B.Points 3) ≃+
      (↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K))))
    (e : ZMod 3 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (σ : Additive (rootsOfUnity 3 (AlgebraicClosure K)) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (act : ↥(division A.Points 3) ≃+ ↥(division A.Points 3))
    (move : ∀ a, (act a).val = (show Gal K from residueRestriction K L s) • a.val)
    (transport : ∀ d d' : division B.Points 3,
      d'.val = (show Gal K from residueRestriction K L s) • d.val →
      dual d' = (σ.comp (dual d)).comp act.symm.toAddMonoidHom)
    {H J : Type} [AddCommGroup H] [AddCommGroup J]
    (f : H ≃+ ↥(division U.variety.Points 3)) (g : J ≃+ ↥(division V.variety.Points 3))
    (v : H) (w : J)
    (nz : dual (residueLevel138 V 3 (g w)) (residueLevel138 U 3 (f v)) ≠ 0) :
    dual (residueLevel138 V 3 (g (geo7Perm V.variety g s w)))
      (residueLevel138 U 3 (f (geo7Perm U.variety f s v))) =
      dual (residueLevel138 V 3 (g w)) (residueLevel138 U 3 (f v)) ↔
      e.symm (σ (e 1)) = 1 := by
  have cov : ∀ d d' : division B.Points 3,
      d'.val = (show Gal K from residueRestriction K L s) • d.val →
      (dual d').comp act.toAddMonoidHom = σ.comp (dual d) := by
    intro d d' hd
    rw [transport d d' hd]
    apply AddMonoidHom.ext
    intro a
    change σ (dual d (act.symm (act a))) = σ (dual d a)
    rw [act.symm_apply_apply]
  have he := evalFrame70C4 U V s dual e σ act move cov f g v w
  have hne : e.symm (dual (residueLevel138 V 3 (g w))
      (residueLevel138 U 3 (f v))) ≠ 0 := by
    intro h
    exact nz (e.symm.injective (h.trans (map_zero e.symm).symm))
  constructor
  · intro h
    rw [h] at he
    apply mul_right_cancel₀ hne
    rw [one_mul]
    exact he.symm
  · intro h
    apply e.symm.injective
    rw [he, h, one_mul]

theorem fixedRoot72D4 (e : ZMod 3 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (σ : Additive (rootsOfUnity 3 (AlgebraicClosure K)) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure K))) :
    e.symm (σ (e 1)) = 1 ↔ ∀ x, σ x = x := by
  constructor
  · intro h x
    apply e.symm.injective
    have hx := root_equiv81 e σ (e.symm (σ (e 1))) (e.apply_symm_apply _).symm x
    rw [hx, h, one_mul]
  · intro h
    rw [h, e.symm_apply_apply]

end Q473Plus
