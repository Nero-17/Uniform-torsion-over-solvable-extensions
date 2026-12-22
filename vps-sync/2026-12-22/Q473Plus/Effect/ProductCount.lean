import Q473Plus.Effect.ProductTarget
import Q473Plus.Effect.AffineSupported
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K : Type} [Field K]

open ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
theorem product_count [NumberField K] [Encodable K] [DecidableEq K] (a : Ranked K) [LocallyOfFiniteType a.family.t] [IsIntegral a.family.B]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    (hr : 0 < a.r) (hdim : 0 < a.d)
    (bd : topologicalKrullDim a.family.B ≤ a.d.pred)
    (fib : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    {I : Type} [Fintype I] {T : Scheme.{0}} [IsIntegral T]
    (t : T ⟶ Spec (CommRingCat.of K)) (u : a.family.X ⟶ T)
    (cart : IsPullback u a.family.π t a.family.t)
    (b : Spec (CommRingCat.of K) ⟶ a.family.B) (hb : b ≫ a.family.t = 𝟙 _)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension) :
    ∃ C : SeedAtlas a 1, C.chart ≫ (a.family.powers.q 1 ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
    ∃ i, seedValid C.x C.E C.rel i = true ∧
      let s := seedStage a 1 C.D C.chart C.x i
      ∃ h : s.Valid,

      (∀ j, ∃ y, Tree (s.realizedBranch h j).val y) →
      ∃ y, Tree a y ∧ Degree.familyBound a.family y := by
  obtain ⟨C,base⟩ := sameRankAtlas a hr hdim bd fib (fun f _ => fieldFibreBound_of_topological f) 1
  obtain ⟨i,ok,h,step,drop⟩ :=
    product_target_stage a C t u cart b hb g empty solvers citations hd dimension general ext
  refine ⟨C,base,i,ok,h,fun kids => ?_⟩
  let s := seedStage a 1 C.D C.chart C.x i
  let Q := fun _ : Ranked K => True
  let c : Candidate (Subtype Q) := Candidate.projection 1 ⟨(s.realizedBranch h none).val,trivial⟩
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
      fin_cases j
      exact kids (some 0)
  obtain ⟨y,tree⟩ := Tree.join a p hp all
  exact ⟨y,tree,tree.sound⟩
#print axioms product_count
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
