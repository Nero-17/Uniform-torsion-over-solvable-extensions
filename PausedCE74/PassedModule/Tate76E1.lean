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

theorem arrowEval76E1
    (ha : i.hom = (overChange A (residueSpecMap K L) W.obj).symm
      (D.eval W.obj (f.app W.obj (𝟙 W.obj)))) :
    D.eval W.obj (f.app W.obj (𝟙 W.obj)) =
      overChange A (residueSpecMap K L) W.obj i.hom := by
  rw [ha, Equiv.apply_symm_apply]

noncomputable def fiberDivision76E1 {X Y : AbelianVariety L} (g : GroundMap X Y)
    (n : ℕ) (x : division X.Points n) : division Y.Points n :=
  ⟨g.pts x.val, by
    change n • g.pts x.val = 0
    rw [← map_nsmul, show n • x.val = 0 from x.property, map_zero]⟩

theorem fiberInversePair76E1
    (ha : i.hom = (overChange A (residueSpecMap K L) W.obj).symm
      (D.eval W.obj (f.app W.obj (𝟙 W.obj))))
    (n : ℕ) {C : Type*}
    (source : ↥(division W.Points n) → ↥(division W.Points n) → C)
    (target : ↥(division D.variety.Points n) → ↥(division D.variety.Points n) → C)
    (forward : ∀ x y, target (fiberDivision76E1 f n x) (fiberDivision76E1 f n y) =
      source x y) (x y : division D.variety.Points n) :
    source (fiberDivision76E1 (fiberInverse66 i D f (arrowEval76E1 i D f ha)) n x)
      (fiberDivision76E1 (fiberInverse66 i D f (arrowEval76E1 i D f ha)) n y) = target x y := by
  have cancel (z : division D.variety.Points n) :
      fiberDivision76E1 f n (fiberDivision76E1 (fiberInverse66 i D f (arrowEval76E1 i D f ha)) n z) = z := by
    apply Subtype.ext
    exact (fiberInverseIdentities66 i D f (arrowEval76E1 i D f ha)).2 (geometricSpec L) z.val
  rw [← forward, cancel, cancel]
end Q473Plus.Effect.RankTables
