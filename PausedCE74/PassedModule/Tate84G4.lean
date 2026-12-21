import Tate80F4
import TateGeo7

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A B : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    (V : PullbackModel B (residueSpecMap K L))

theorem fixedFrame84G4 (s : Gal L)
    (dual : ↥(division B.Points 3) ≃+
      (↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K))))
    (e : ZMod 3 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (act : ↥(division A.Points 3) ≃+ ↥(division A.Points 3))
    (move : ∀ a, (act a).val = (show Gal K from residueRestriction K L s) • a.val)
    (transport : ∀ d d' : division B.Points 3,
      d'.val = (show Gal K from residueRestriction K L s) • d.val →
      dual d' = ((rootAction76E4 (residueRestriction K L s)).comp (dual d)).comp act.symm.toAddMonoidHom)
    {H : Type} [AddCommGroup H] {r : ℕ} (hr : 0 < r)
    (f : H ≃+ ↥(division U.variety.Points 3)) (g : (Fin (2*r) → ZMod 3) ≃+ ↥(division V.variety.Points 3))

    (hf : ∀ a, geo7Perm U.variety f s a = a)
    (hg : ∀ d, geo7Perm V.variety g s d = d) :
    ∀ z : ↥(rootsOfUnity 3 (AlgebraicClosure K)),
      (show Gal K from residueRestriction K L s).toMonoidHom (z.val : AlgebraicClosure K) =
        (z.val : AlgebraicClosure K) := by
  let i : Fin (2*r) := ⟨0, by omega⟩
  have h : (Pi.single i (1 : ZMod 3) : Fin (2*r) → ZMod 3) ≠ 0 := by
    intro he
    have hi := congrFun he i
    simpa using hi
  have hn : residueLevel138 V 3 (g (Pi.single i 1)) ≠ 0 := by
    intro he
    apply h
    apply g.injective
    apply (residueLevel138 V 3).injective
    rw [he, map_zero, map_zero]
  exact fixedFrame80F4 U V s dual e act move transport f g
    (residueLevel138 V 3 (g (Pi.single i 1))) hn hf hg

end Q473Plus
