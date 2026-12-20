import SearchEffective23Query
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

theorem AtlasFieldDisc.generate_canonical23 (k : ℕ) :
    D.generate C base ext large ref refs k =
      (Encodable.decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) k).bind fun x =>
        atlasTrialDisc C base D.w D.hw D.F D.hF D.basis D.M D.table D.α D.field D.hf solver ext
          (fieldDecision decideAtlas D.α D.field D.hf) large
          (fieldDecision_correct (Ω := Ω) decideAtlas D.α D.field D.hf decideAtlas_correct)
          ref refs (fun π => fixed_canonical_exists π) D.empty D.applySolver
          x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  let run := fun (s : Query D.L Empty → Bool)
      (h : ∀ q, s q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) =>
    atlasSearchDisc C base D.w D.hw D.F D.hF D.basis D.M D.table D.α D.field D.hf solver ext
      s large h ref refs (fun π => fixed_canonical_exists π) D.empty D.applySolver k
  have agree : ∀ s h, D.solve = s → run D.solve D.correct = run s h := by
    intro s h e
    subst s
    rfl
  exact agree _ (fieldDecision_correct (Ω := Ω) decideAtlas D.α D.field D.hf decideAtlas_correct)
    D.solve_eq_fieldDecision23

#print axioms AtlasFieldDisc.generate_canonical23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
