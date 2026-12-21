import TateNative20Frame
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix Q473Plus.Cad.Fiber7

theorem localAllLevelsNative31
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) 
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (D : PullbackModel A (residueSpecMap K L))
    (cover : Over (Spec (.of L)) ⥤ Over (Spec (.of L)))
    (π : cover ⟶ 𝟭 _)
    (localMap : ∀ T, W.variety.sections (cover.obj T) ≃+ D.variety.sections (cover.obj T))
    (nat : ∀ {S T} (u : S ⟶ T) (x : W.variety.sections (cover.obj T)),
      localMap S (W.variety.restrict (cover.map u) x) = D.variety.restrict (cover.map u) (localMap T x))
    (eff : ∀ T, EffectiveEpi (π.app T))
    (cmp : ∀ T, W.variety.sections (pullback (π.app T) (π.app T)) ≃+
      D.variety.sections (pullback (π.app T) (π.app T)))
    (ua : ∀ T x, D.variety.restrict (pullback.fst (π.app T) (π.app T)) (localMap T x) =
      cmp T (W.variety.restrict (pullback.fst (π.app T) (π.app T)) x))
    (ub : ∀ T x, D.variety.restrict (pullback.snd (π.app T) (π.app T)) (localMap T x) =
      cmp T (W.variety.restrict (pullback.snd (π.app T) (π.app T)) x))
    :
    ∃ U : PullbackModel A (residueSpecMap K L), U.variety = W.variety ∧
      (∀ m n k : ℕ, ∀ x : division U.variety.Points m, ∀ y : division U.variety.Points n,
        (residueLevel138 U m x).val = k • (residueLevel138 U n y).val ↔ x.val = k • y.val) ∧
      ∀ (s : Gal L) (m : ℕ),
        (∀ y : division A.Points m, (show Gal K from residueRestriction K L s) • y.val = y.val) ↔
        (∀ x : division W.variety.Points m, s • x.val = x.val) := by
  obtain ⟨f, bij, _, _⟩ := descentModel149 W.variety D cover π localMap nat eff cmp ua ub
  let U := comparisonModel145 D f bij
  exact ⟨U, rfl, residueTransition138 U, fun s m => residueFixed138 U s m⟩

end Q473Plus.Effect.RankTables
