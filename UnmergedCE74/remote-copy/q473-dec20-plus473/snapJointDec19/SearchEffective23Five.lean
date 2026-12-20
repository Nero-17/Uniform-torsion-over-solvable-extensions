import SearchEffective23RunTrial
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query Cardinal
open Q473Plus.Effect.FiniteProof
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
attribute [local instance] AtlasFieldDisc.fieldL AtlasFieldDisc.countableL AtlasFieldDisc.decL
  AtlasFieldDisc.encL AtlasFieldDisc.extensions AtlasFieldDisc.finiteL AtlasFieldDisc.numberL AtlasFieldDisc.omegaL
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4500
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {solver : Input × ℤ →. Cut}
    (D : AtlasFieldDisc K Ω solver) {a₀ : Ranked K} {n : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)

abbrev FiveDigits23 := ℕ × ℕ × ℕ × ℕ × ℕ

def decodeFive23 (k : ℕ) : FiveDigits23 :=
  (Encodable.decode (α := FiveDigits23) k).getD (0,0,0,0,0)

theorem decodeFive23_primrec : Primrec decodeFive23 :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const (0,0,0,0,0))

theorem decodeFive23_total (k : ℕ) :
    Encodable.decode (α := FiveDigits23) k = Option.some (decodeFive23 k) := by
  simp [decodeFive23, FiveDigits23]

def AtlasFieldDisc.rawTrial23 (x : FiveDigits23) : Bool :=
  atlasTrialTest23 C base D.w D.hw D.F D.hF D.basis D.M D.table D.α D.field D.hf solver ext
    (fieldDecision decideAtlas D.α D.field D.hf) large
    (fieldDecision_correct (Ω := Ω) decideAtlas D.α D.field D.hf decideAtlas_correct)
    ref refs (fun π => fixed_canonical_exists π) D.empty D.applySolver
    x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem AtlasFieldDisc.runTrial23_raw (k : ℕ) :
    D.runTrial23 C base ext large ref refs k =
      D.rawTrial23 C base ext large ref refs (decodeFive23 k) := by
  unfold AtlasFieldDisc.runTrial23
  rw [decodeFive23_total]
  rfl

#print axioms decodeFive23_primrec
#print axioms decodeFive23_total
#print axioms AtlasFieldDisc.runTrial23_raw
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
