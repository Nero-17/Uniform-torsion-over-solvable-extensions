import TateGeo149
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem marking_point_natural112 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} (W : AbelianVariety L)
    (D : PullbackModel A (residueSpecMap K L))
    (U : Over (Spec (.of L)))
    (chart : ∀ T, (T ⟶ U) → W.sections T ≃+ D.variety.sections T)
    (I : Over (Spec (.of L)) → Type*) (C : Type*)
    (src : ∀ T, (T ⟶ U) → I T → W.sections T → C)
    (tgt : ∀ T, (T ⟶ U) → I T → D.variety.sections T → C)
    (detect : ∀ T a, Function.Injective (fun y => fun i => tgt T a i y))
    (matchChart : ∀ T a i x, tgt T a i (chart T a x) = src T a i x)
    (testMap : ∀ {S T : Over (Spec (.of L))}, (S ⟶ T) → I S → I T)
    (pull : ∀ {S T : Over (Spec (.of L))}, (S ⟶ T) → I S → C → C)
    (srcRes : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (i : I S) (x : W.sections T),
      src S (u ≫ a) i (W.restrict u x) = pull u i (src T a (testMap u i) x))
    (tgtRes : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (i : I S) (y : D.variety.sections T),
      tgt S (u ≫ a) i (D.variety.restrict u y) = pull u i (tgt T a (testMap u i) y)) :
    ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (x : W.sections T),
      chart S (u ≫ a) (W.restrict u x) = D.variety.restrict u (chart T a x) := by
  intro S T u a x
  apply detect S (u ≫ a)
  funext i
  change tgt S (u ≫ a) i (chart S (u ≫ a) (W.restrict u x)) =
    tgt S (u ≫ a) i (D.variety.restrict u (chart T a x))
  rw [matchChart,srcRes,tgtRes,matchChart]

#print axioms marking_point_natural112
end Q473Plus.Effect.RankTables
