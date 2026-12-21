import TateNative125Chart
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem descentTorsor126 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} (W : AbelianVariety L)
    (D : PullbackModel A (residueSpecMap K L))
    (cover : Over (Spec (.of L)) ⥤ Over (Spec (.of L)))
    (π : cover ⟶ 𝟭 _)
    (U : Over (Spec (.of L))) (mark : ∀ T, cover.obj T ⟶ U)
    (M : ∀ T : Over (Spec (.of L)), (T ⟶ U) → Type)
    [∀ T a, AddCommGroup (M T a)]
    (sourceChart : ∀ T a, W.sections T ≃+ M T a)
    (targetChart : ∀ T a, D.variety.sections T ≃+ M T a)
    (transition : ∀ T (a b : T ⟶ U), ∃ e : M T a ≃+ M T b,
      (∀ x, e (sourceChart T a x) = sourceChart T b x) ∧
      (∀ y, e (targetChart T a y) = targetChart T b y))
    (naturalChart : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (x : W.sections T),
      (targetChart S (u ≫ a)).symm (sourceChart S (u ≫ a) (W.restrict u x)) =
        D.variety.restrict u ((targetChart T a).symm (sourceChart T a x)))
    (eff : ∀ T, EffectiveEpi (π.app T)) :
    ∃ (f : GroundMap W D.variety) (bij : ∀ T, Function.Bijective (f.app T)),
      (∀ T x, fiberSections52A1 A W (canonicalArrow144 (comparisonModel145 D f bij)) T x =
        D.eval T (f.app T x)) ∧
      ∀ g : GroundMap W D.variety, (∀ T x, D.variety.restrict (π.app T) (g.app T x) =
        (targetChart _ (mark T)).symm (sourceChart _ (mark T) (W.restrict (π.app T) x))) ↔ ∀ T x, g.app T x = f.app T x := by
  refine descentChart125 W D cover π U mark
    (fun T a => (sourceChart T a).trans (targetChart T a).symm) naturalChart ?_ eff
  intro T a b x
  obtain ⟨e, hs, ht⟩ := transition T a b
  change (targetChart T a).symm (sourceChart T a x) =
    (targetChart T b).symm (sourceChart T b x)
  apply (targetChart T b).injective
  rw [AddEquiv.apply_symm_apply, ← ht, AddEquiv.apply_symm_apply, hs]

end Q473Plus.Effect.RankTables
