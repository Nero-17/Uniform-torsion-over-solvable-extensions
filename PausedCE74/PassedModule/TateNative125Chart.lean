import TateGeo149
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem descentChart125 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} (W : AbelianVariety L)
    (D : PullbackModel A (residueSpecMap K L))
    (cover : Over (Spec (.of L)) ⥤ Over (Spec (.of L)))
    (π : cover ⟶ 𝟭 _)
    (U : Over (Spec (.of L))) (mark : ∀ T, cover.obj T ⟶ U)
    (chart : ∀ T, (T ⟶ U) → W.sections T ≃+ D.variety.sections T)
    (naturalChart : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (x : W.sections T),
      chart S (u ≫ a) (W.restrict u x) = D.variety.restrict u (chart T a x))
    (changeMark : ∀ T (a b : T ⟶ U) (x : W.sections T), chart T a x = chart T b x)
    (eff : ∀ T, EffectiveEpi (π.app T)) :
    ∃ (f : GroundMap W D.variety) (bij : ∀ T, Function.Bijective (f.app T)),
      (∀ T x, fiberSections52A1 A W (canonicalArrow144 (comparisonModel145 D f bij)) T x =
        D.eval T (f.app T x)) ∧
      ∀ g : GroundMap W D.variety, (∀ T x, D.variety.restrict (π.app T) (g.app T x) =
        chart (cover.obj T) (mark T) (W.restrict (π.app T) x)) ↔ ∀ T x, g.app T x = f.app T x := by
  refine descentModel149 W D cover π (fun T => chart (cover.obj T) (mark T)) ?_ eff
    (fun T => chart _ (pullback.fst (π.app T) (π.app T) ≫ mark T)) ?_ ?_
  · intro S T u x
    exact (changeMark _ (mark S) (cover.map u ≫ mark T) _).trans
      (naturalChart (cover.map u) (mark T) x)
  · intro T x
    exact (naturalChart (pullback.fst (π.app T) (π.app T)) (mark T) x).symm
  · intro T x
    exact (naturalChart (pullback.snd (π.app T) (π.app T)) (mark T) x).symm.trans
      (changeMark _ _ (pullback.fst (π.app T) (π.app T) ≫ mark T) _)

end Q473Plus.Effect.RankTables
