import MarkingCoverDetectNative113
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem marking_cover_change113 {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : AbelianVariety K} (W : AbelianVariety L)
    (D : PullbackModel A (residueSpecMap K L))
    (cover : Over (Spec (.of L)) ⥤ Over (Spec (.of L)))
    (π : cover ⟶ 𝟭 _)
    (U : Over (Spec (.of L)))
    (chart : ∀ T, (T ⟶ U) → W.sections T ≃+ D.variety.sections T)
    (naturalChart : ∀ {S T} (u : S ⟶ T) (a : T ⟶ U) (x : W.sections T),
      chart S (u ≫ a) (W.restrict u x) = D.variety.restrict u (chart T a x))
    (eff : ∀ T, EffectiveEpi (π.app T))
    (C : Over (Spec (.of L)) → Type*) [∀ T, AddCommGroup (C T)]
    (coord : ∀ T, D.variety.sections (cover.obj T) ≃+ C T)
    (localEq : ∀ T (a b : T ⟶ U) (x : W.sections (cover.obj T)),
      coord T (chart _ (π.app T ≫ a) x) = coord T (chart _ (π.app T ≫ b) x)) :
    ∀ T (a b : T ⟶ U) (x : W.sections T), chart T a x = chart T b x := by
  intro T a b x
  apply marking_cover_detect113 D.variety (π.app T) (eff T) (coord T)
  exact (congrArg (coord T) (naturalChart (π.app T) a x).symm).trans
    ((localEq T a b (W.restrict (π.app T) x)).trans
      (congrArg (coord T) (naturalChart (π.app T) b x)))

#print axioms marking_cover_change113
end Q473Plus.Effect.RankTables
