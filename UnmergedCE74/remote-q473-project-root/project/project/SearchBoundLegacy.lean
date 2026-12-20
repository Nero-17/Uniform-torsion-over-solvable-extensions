import SearchBoundFieldSearch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
attribute [local instance] AtlasField.fieldL AtlasField.countableL AtlasField.decL
  AtlasField.encL AtlasField.extensions AtlasField.finiteL AtlasField.numberL AtlasField.omegaL
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4500
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {solver : Input × ℤ →. Cut}
    (D : AtlasField K Ω solver)

def AtlasField.toDisc : AtlasFieldDisc K Ω solver where
  L := D.L
  fieldL := D.fieldL
  countableL := D.countableL
  decL := D.decL
  encL := D.encL
  extensions := D.extensions
  finiteL := D.finiteL
  numberL := D.numberL
  omegaL := D.omegaL
  m := D.m
  z := D.z
  w := D.w
  hw := D.hw
  F := D.F
  hF := D.hF
  basis := by rw [← NumberField.totalWeight_eq_finrank, weight_basis D.basis]
  M := D.M
  table := by
    apply le_of_eq
    rw [traceDiscriminant_eq D.basis D.M D.table]
  α := D.α
  field := D.field
  hf := D.hf
  solve := D.solve
  correct := D.correct
  empty := D.empty
  solverCorrect := D.solverCorrect

theorem AtlasField.toDisc_dominates (a₀ : Ranked K) (n : ℕ) :
    D.toDisc.dominates a₀ n ↔ D.dominates a₀ n := Iff.rfl

theorem AtlasField.toDisc_generate {a₀ : Ranked K} {n : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations) (v : ℕ) :
    D.toDisc.generate C base ext large ref refs v =
      D.generate C base ext large ref refs v := rfl

#print axioms AtlasField.toDisc_generate
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
