import SearchDiscDecision
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query Q473Plus.Effect.FiniteProof
attribute [local instance] AtlasFieldDisc.fieldL AtlasFieldDisc.countableL AtlasFieldDisc.decL
  AtlasFieldDisc.encL AtlasFieldDisc.extensions AtlasFieldDisc.finiteL AtlasFieldDisc.numberL AtlasFieldDisc.omegaL
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {solver : Input × ℤ →. Cut}
    (D : AtlasFieldDisc K Ω solver)

theorem AtlasFieldDisc.solve_eq_fieldDecision23 :
    D.solve = fieldDecision decideAtlas D.α D.field D.hf := by
  funext q
  apply Bool.eq_iff_iff.mpr
  exact (D.correct q).trans
    ((fieldDecision_correct (Ω := Ω) decideAtlas D.α D.field D.hf decideAtlas_correct) q).symm

#print axioms AtlasFieldDisc.solve_eq_fieldDecision23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
