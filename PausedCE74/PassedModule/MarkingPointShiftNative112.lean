import TateGeo149
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem marking_point_shift112 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} (W : AbelianVariety L)
    (D : PullbackModel A (residueSpecMap K L))
    (U : Over (Spec (.of L)))
    (chart : ∀ T, (T ⟶ U) → W.sections T ≃+ D.variety.sections T)
    (I : Over (Spec (.of L)) → Type*) (C G : Type*)
    (src : ∀ T, (T ⟶ U) → I T → W.sections T → C)
    (tgt : ∀ T, (T ⟶ U) → I T → D.variety.sections T → C)
    (detect : ∀ T a, Function.Injective (fun y => fun i => tgt T a i y))
    (matchChart : ∀ T a i x, tgt T a i (chart T a x) = src T a i x)
    (act : G → C → C)
    (localShift : ∀ T (a b : T ⟶ U) (i : I T), ∃ u : G,
      (∀ x, src T b i x = act u (src T a i x)) ∧
      (∀ y, tgt T b i y = act u (tgt T a i y))) :
    ∀ T (a b : T ⟶ U) (x : W.sections T), chart T a x = chart T b x := by
  intro T a b x
  apply detect T b
  funext i
  obtain ⟨u,hs,ht⟩ := localShift T a b i
  change tgt T b i (chart T a x) = tgt T b i (chart T b x)
  rw [ht,matchChart,matchChart,hs]

#print axioms marking_point_shift112
end Q473Plus.Effect.RankTables
