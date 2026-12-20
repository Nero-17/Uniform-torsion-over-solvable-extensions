import PositiveSeed
import Q473Plus.Effect.ProductCount
import Q473Plus.Effect.SeedAvoid
import Q473Plus.Effect.FixedPower
import Q473Plus.Effect.RealizedTarget
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem positive_count (C : SeedAtlas a n)
    {L I : Type} [Field L] [NumberField L] [DecidableEq L] [Fintype I]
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

    ExactAnswer t solvers (fun Z =>
      let U := pullback.fst (a.family.powers.q n ≫ a.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a n C.D C.chart C.x i
      ∃ h : s.Valid, s.V n ⊆ U ∧
      ((∀ j, ∃ y, Tree (s.realizedBranch h j).val y) →
      ∃ y, Tree a y ∧ Degree.familyBound a.family y)) := by
  obtain ⟨R,ring,dom,alg,k,imm,r,base,op,ne,i,ok,h,sub,avoid⟩ :=
    positive_seed C f j p t compat g empty solvers citations hd dimension general ext
  refine ⟨R,ring,dom,alg,k,imm,r,base,op,ne,i,ok,h,sub,fun kids => ?_⟩
  let s := seedStage a n C.D C.chart C.x i
  obtain ⟨step,drop⟩ := Stage.realizedProjection s h avoid
  let Q := fun _ : Ranked K => True
  let c : Candidate (Subtype Q) := Candidate.projection n ⟨(s.realizedBranch h none).val,trivial⟩
    (fun j => ⟨(s.realizedBranch h (some j)).val,trivial⟩)
  let p := Candidate.compile (measure Q) ⟨a,trivial⟩ c drop
  have hp : handles ⟨a,trivial⟩ a.family p := handles.search c step drop
  have all : ∀ z ∈ Machine.support p, ∃ y, Tree z.val.val y := by
    intro z hz
    simp only [p,c,Candidate.compile,Machine.support] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact kids none
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hz
      subst z
      simpa [s, j.isLt] using kids (some j)
  obtain ⟨y,tree⟩ := Tree.join a p hp all
  exact ⟨y,tree,tree.sound⟩
#print axioms positive_count
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags





