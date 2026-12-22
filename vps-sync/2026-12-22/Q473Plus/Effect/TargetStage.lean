import Q473Plus.Effect.StageProjection
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.SchemeCitations
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K : Type} [Field K] {P : Ranked K → Prop}

open ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
theorem target_stage [Encodable K] [DecidableEq K] (a : Ranked K) (n : ℕ) (C : SeedAtlas a n)
    {L I : Type} [Field L] [NumberField L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension) :
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid,
      let Q : Ranked K → Prop := fun _ => True
      let c : Candidate (Subtype Q) := Candidate.projection n ⟨(s.realizedBranch h none).val,trivial⟩
        (fun j => ⟨(s.realizedBranch h (some j)).val,trivial⟩)
      realizedStep Q ⟨a,trivial⟩ c ∧ Candidate.decreases (measure Q) ⟨a,trivial⟩ c = true := by
  obtain ⟨Z,closed,miss,cover⟩ :=
    atlas_nondense_of_citations t g empty solvers citations hd dimension general ext
  have proper : Zᶜ.Nonempty := ⟨genericPoint T,miss⟩
  obtain ⟨op,ne,avoid⟩ := fixed_power_open _ f j p t compat Z closed proper cover
  obtain ⟨i,ok,h,_,avoid'⟩ := seed_avoid C _ op ne avoid
  exact ⟨i,ok,h,Stage.realizedProjection _ h avoid'⟩
#print axioms target_stage
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
