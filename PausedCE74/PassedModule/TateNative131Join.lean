import TateNative130Scheme
import TateNative130Over
import TateNative130Fpqc
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem descentEtale131 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} (W : AbelianVariety L)
    (D : PullbackModel A (residueSpecMap K L))
    (U : Over (Spec (.of L))) [Etale U.hom] [Surjective U.hom]
    (chart : ∀ T, (T ⟶ U) → W.sections T ≃+ D.variety.sections T)
    (naturalChart : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (x : W.sections T),
      chart S (u ≫ a) (W.restrict u x) = D.variety.restrict u (chart T a x))
    (changeMark : ∀ T (a b : T ⟶ U) (x : W.sections T), chart T a x = chart T b x) :
    ∃ (f : GroundMap W D.variety) (bij : ∀ T, Function.Bijective (f.app T)),
      (∀ T x, fiberSections52A1 A W (canonicalArrow144 (comparisonModel145 D f bij)) T x =
        D.eval T (f.app T x)) ∧
      ∀ g : GroundMap W D.variety, (∀ T x, D.variety.restrict ((schemeProjection130 U).app T) (g.app T x) =
        chart ((schemeCover130 U).obj T) (schemeMark130 U T) (W.restrict ((schemeProjection130 U).app T) x)) ↔ ∀ T x, g.app T x = f.app T x := by
  refine descentChart125 W D (schemeCover130 U) (schemeProjection130 U) U
    (schemeMark130 U) chart naturalChart changeMark ?_
  intro T
  letI : EffectiveEpi ((schemeProjection130 U).app T).left := schemeFpqc130 T U
  exact schemeOver130 ((schemeProjection130 U).app T)

end Q473Plus.Effect.RankTables
