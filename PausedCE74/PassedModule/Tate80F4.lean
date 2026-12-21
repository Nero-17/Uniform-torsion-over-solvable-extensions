import Tate76E4
import TateGeo7

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A B : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    (V : PullbackModel B (residueSpecMap K L))

theorem fixedFrame80F4 (s : Gal L)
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
    (d : division B.Points 3) (hn : d ≠ 0)
    (hf : ∀ a, geo7Perm U.variety f s a = a)
    (hg : ∀ d, geo7Perm V.variety g s d = d) :
    ∀ z : ↥(rootsOfUnity 3 (AlgebraicClosure K)),
      (show Gal K from residueRestriction K L s).toMonoidHom (z.val : AlgebraicClosure K) =
        (z.val : AlgebraicClosure K) := by
  have hd : dual d ≠ 0 := by
    intro h
    exact hn (dual.injective (h.trans (map_zero dual).symm))
  obtain ⟨a, ha⟩ : ∃ a, dual d a ≠ 0 := by
    by_contra h
    apply hd
    apply AddMonoidHom.ext
    intro a
    exact Classical.byContradiction (fun hne => h ⟨a, hne⟩)
  obtain ⟨v, hv⟩ := (f.trans (residueLevel138 U 3)).surjective a
  obtain ⟨w, hw⟩ := (g.trans (residueLevel138 V 3)).surjective d
  change residueLevel138 U 3 (f v) = a at hv
  change residueLevel138 V 3 (g w) = d at hw
  exact fixedFrame76E4 U V s dual e act move transport f g v w
    (by rw [hw, hv]; exact ha) hf hg

end Q473Plus
