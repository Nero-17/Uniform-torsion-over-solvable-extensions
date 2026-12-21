import MarkingPointShiftNative112
import MarkingPointNaturalNative112
import TateNative125Chart
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem marking_point_descent112 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} (W : AbelianVariety L)
    (D : PullbackModel A (residueSpecMap K L))
    (cover : Over (Spec (.of L)) ⥤ Over (Spec (.of L)))
    (π : cover ⟶ 𝟭 _)
    (U : Over (Spec (.of L))) (mark : ∀ T, cover.obj T ⟶ U)
    (chart : ∀ T, (T ⟶ U) → W.sections T ≃+ D.variety.sections T)
    (I : Over (Spec (.of L)) → Type*) (C G : Type*)
    (src : ∀ T, (T ⟶ U) → I T → W.sections T → C)
    (tgt : ∀ T, (T ⟶ U) → I T → D.variety.sections T → C)
    (detect : ∀ T a, Function.Injective (fun y => fun i => tgt T a i y))
    (matchChart : ∀ T a i x, tgt T a i (chart T a x) = src T a i x)
    (act : G → C → C)
    (localShift : ∀ T (a b : T ⟶ U) (i : I T), ∃ u : G,
      (∀ x, src T b i x = act u (src T a i x)) ∧
      (∀ y, tgt T b i y = act u (tgt T a i y)))
    (testMap : ∀ {S T : Over (Spec (.of L))}, (S ⟶ T) → I S → I T)
    (pull : ∀ {S T : Over (Spec (.of L))}, (S ⟶ T) → I S → C → C)
    (srcRes : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (i : I S) (x : W.sections T),
      src S (u ≫ a) i (W.restrict u x) = pull u i (src T a (testMap u i) x))
    (tgtRes : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (i : I S) (y : D.variety.sections T),
      tgt S (u ≫ a) i (D.variety.restrict u y) = pull u i (tgt T a (testMap u i) y))
    (eff : ∀ T, EffectiveEpi (π.app T)) :
    ∃ (f : GroundMap W D.variety) (bij : ∀ T, Function.Bijective (f.app T)),
      (∀ T x, fiberSections52A1 A W (canonicalArrow144 (comparisonModel145 D f bij)) T x =
        D.eval T (f.app T x)) ∧
      ∀ g : GroundMap W D.variety, (∀ T x, D.variety.restrict (π.app T) (g.app T x) =
        chart (cover.obj T) (mark T) (W.restrict (π.app T) x)) ↔ ∀ T x, g.app T x = f.app T x := by
  exact descentChart125 W D cover π U mark chart
    (marking_point_natural112 W D U chart I C src tgt detect matchChart
      testMap pull srcRes tgtRes)
    (marking_point_shift112 W D U chart I C G src tgt detect matchChart act localShift) eff

#print axioms marking_point_descent112
end Q473Plus.Effect.RankTables
