import B1
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {W : AbelianVariety L}
    (i : W.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (D : PullbackModel A (residueSpecMap K L)) (f : GroundMap W D.variety)
    (h : D.eval W.obj (f.app W.obj (𝟙 W.obj)) =
      overChange A (residueSpecMap K L) W.obj i.hom)

theorem fiberInversePolarized72D1 {p : ℕ} [Fact p.Prime] {C : Type*}
    (source : geometricTate W p → geometricTate W p → C)
    (target : geometricTate D.variety p → geometricTate D.variety p → C)
    (e : geometricTate W p ≃ₗ[ℤ_[p]] geometricTate D.variety p)
    (forward : ∀ x n, ((e x).val n).val = f.pts (x.val n).val)
    (polarized : ∀ x y, target (e x) (e y) = source x y) :
    (∀ y n, ((e.symm y).val n).val = (fiberInverse66 i D f h).pts (y.val n).val) ∧
    ∀ y z, source (e.symm y) (e.symm z) = target y z := by
  constructor
  · intro y n
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, forward]
    exact ((fiberInverseIdentities66 i D f h).1 (geometricSpec L) (x.val n).val).symm
  · intro y z
    rw [← polarized, e.apply_symm_apply, e.apply_symm_apply]
end Q473Plus.Effect.RankTables
