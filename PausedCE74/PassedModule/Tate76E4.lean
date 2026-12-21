import Tate72D4
import TateGeo7

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A B : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    (V : PullbackModel B (residueSpecMap K L))

noncomputable def rootAction76E4 (t : Gal K) :
    Additive (rootsOfUnity 3 (AlgebraicClosure K)) →+
    Additive (rootsOfUnity 3 (AlgebraicClosure K)) where
  toFun x := Additive.ofMul ⟨Units.map t.toMonoidHom x.toMul.val, by
    change (Units.map t.toMonoidHom x.toMul.val) ^ (3 : ℕ) = 1
    rw [← map_pow, show x.toMul.val ^ (3 : ℕ) = 1 from x.toMul.property, map_one]⟩
  map_zero' := by
    apply congrArg Additive.ofMul
    apply Subtype.ext
    exact map_one (Units.map t.toMonoidHom)
  map_add' x y := by
    apply congrArg Additive.ofMul
    apply Subtype.ext
    exact map_mul (Units.map t.toMonoidHom) x.toMul.val y.toMul.val

theorem fixedFrame76E4 (s : Gal L)
    (dual : ↥(division B.Points 3) ≃+
      (↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K))))
    (e : ZMod 3 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (act : ↥(division A.Points 3) ≃+ ↥(division A.Points 3))
    (move : ∀ a, (act a).val = (show Gal K from residueRestriction K L s) • a.val)
    (transport : ∀ d d' : division B.Points 3,
      d'.val = (show Gal K from residueRestriction K L s) • d.val →
      dual d' = ((rootAction76E4 (residueRestriction K L s)).comp (dual d)).comp act.symm.toAddMonoidHom)
    {H J : Type} [AddCommGroup H] [AddCommGroup J]
    (f : H ≃+ ↥(division U.variety.Points 3)) (g : J ≃+ ↥(division V.variety.Points 3))
    (v : H) (w : J)
    (nz : dual (residueLevel138 V 3 (g w)) (residueLevel138 U 3 (f v)) ≠ 0) 
    (hf : ∀ a, geo7Perm U.variety f s a = a)
    (hg : ∀ d, geo7Perm V.variety g s d = d) :
    ∀ z : ↥(rootsOfUnity 3 (AlgebraicClosure K)),
      (show Gal K from residueRestriction K L s).toMonoidHom (z.val : AlgebraicClosure K) =
        (z.val : AlgebraicClosure K) := by
  have h := (dualFrame72D4 U V s dual e (rootAction76E4 (residueRestriction K L s))
    act move transport f g v w nz).mp (by rw [hf, hg])
  intro z
  have hz := (fixedRoot72D4 e _).mp h (Additive.ofMul z)
  exact congrArg (fun x : Additive (rootsOfUnity 3 (AlgebraicClosure K)) =>
    (x.toMul.val : AlgebraicClosure K)) hz

end Q473Plus
