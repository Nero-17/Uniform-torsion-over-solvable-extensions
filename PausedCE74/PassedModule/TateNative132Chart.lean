import TateNative132Fiber
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem parameterChart132 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} (W : AbelianVariety L)
    (D : PullbackModel A (residueSpecMap K L))
    {S P : Scheme} (b : Spec (.of L) ⟶ S) (q : P ⟶ S) [Etale q] [Surjective q]
    (chart : ∀ T : Over (Spec (.of L)), {a : T.left ⟶ P // a ≫ q = T.hom ≫ b} →
      W.sections T ≃+ D.variety.sections T)
    (nat : ∀ {R T : Over (Spec (.of L))} (u : R ⟶ T)
      (a : {a : T.left ⟶ P // a ≫ q = T.hom ≫ b})
      (c : {c : R.left ⟶ P // c ≫ q = R.hom ≫ b}), c.val = u.left ≫ a.val →
      ∀ x, chart R c (W.restrict u x) = D.variety.restrict u (chart T a x))
    (changeMark : ∀ T a c x, chart T a x = chart T c x) :
    ∃ (f : GroundMap W D.variety) (bij : ∀ T, Function.Bijective (f.app T)),
      ∀ T x, fiberSections52A1 A W (canonicalArrow144 (comparisonModel145 D f bij)) T x =
        D.eval T (f.app T x) := by
  letI : Etale (frameFiber132 b q).hom := show Etale (pullback.fst b q) by infer_instance
  letI : Surjective (frameFiber132 b q).hom := show Surjective (pullback.fst b q) by infer_instance
  obtain ⟨f, bij, ev, _⟩ := descentEtale131 W D (frameFiber132 b q)
    (fun T a => chart T ⟨frameLift132 b q a, frameLiftEq132 b q a⟩)
    (fun u a x => nat u _ _ (frameLiftNat132 b q u a) x)
    (fun T a c x => changeMark T _ _ x)
  exact ⟨f, bij, ev⟩

end Q473Plus.Effect.RankTables
