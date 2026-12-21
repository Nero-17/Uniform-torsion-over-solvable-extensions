import TateNative125Chart
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

noncomputable def productCover126 {L : Type} [Field L] (U : Over (Spec (.of L))) :
    Over (Spec (.of L)) ⥤ Over (Spec (.of L)) where
  obj T := T ⨯ U
  map u := prod.lift (prod.fst ≫ u) prod.snd
  map_id T := by
    apply prod.hom_ext <;> simp
  map_comp u v := by
    apply prod.hom_ext <;> simp [Category.assoc]

noncomputable def productProjection126 {L : Type} [Field L] (U : Over (Spec (.of L))) :
    productCover126 U ⟶ 𝟭 _ where
  app T := (prod.fst : T ⨯ U ⟶ T)
  naturality S T u := by
    change prod.lift (prod.fst ≫ u) prod.snd ≫ (prod.fst : T ⨯ U ⟶ T) =
      (prod.fst : S ⨯ U ⟶ S) ≫ u
    rw [prod.lift_fst]

theorem descentProduct126 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} (W : AbelianVariety L)
    (D : PullbackModel A (residueSpecMap K L))
    (U : Over (Spec (.of L)))
    (chart : ∀ T, (T ⟶ U) → W.sections T ≃+ D.variety.sections T)
    (naturalChart : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (x : W.sections T),
      chart S (u ≫ a) (W.restrict u x) = D.variety.restrict u (chart T a x))
    (changeMark : ∀ T (a b : T ⟶ U) (x : W.sections T), chart T a x = chart T b x)
    (eff : ∀ T : Over (Spec (.of L)), EffectiveEpi (prod.fst : T ⨯ U ⟶ T)) :
    ∃ (f : GroundMap W D.variety) (bij : ∀ T, Function.Bijective (f.app T)),
      (∀ T x, fiberSections52A1 A W (canonicalArrow144 (comparisonModel145 D f bij)) T x =
        D.eval T (f.app T x)) ∧
      ∀ g : GroundMap W D.variety, (∀ T x,
        D.variety.restrict (prod.fst : T ⨯ U ⟶ T) (g.app T x) =
          chart (T ⨯ U) prod.snd (W.restrict (prod.fst : T ⨯ U ⟶ T) x)) ↔
        ∀ T x, g.app T x = f.app T x := by
  exact descentChart125 W D (productCover126 U) (productProjection126 U) U
    (fun T => (prod.snd : T ⨯ U ⟶ U)) chart naturalChart changeMark eff

end Q473Plus.Effect.RankTables
