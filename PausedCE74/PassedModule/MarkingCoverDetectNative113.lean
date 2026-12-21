import TateGeo149
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem marking_cover_detect113 {L : Type} [Field L] [NumberField L]
    (B : AbelianVariety L) {S T : Over (Spec (.of L))}
    (u : S ⟶ T) (hu : EffectiveEpi u)
    {C : Type*} [AddCommGroup C] (e : B.sections S ≃+ C) :
    Function.Injective (fun x => e (B.restrict u x)) := by
  letI : EffectiveEpi u := hu
  intro x y h
  exact (cancel_epi u).mp (e.injective h)

#print axioms marking_cover_detect113
end Q473Plus.Effect.RankTables
