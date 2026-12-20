import SearchDiscPrime
import SearchPowerSubfield
import SearchSchedule
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 3000
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))

variable {Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω]
  (solve : Query K Empty → Bool)
  (solvers : primeSolverReference)

  (ι : AlgebraicClosure K →ₐ[K] Ω)
  (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π) (ext : NormalizedExtension) (prime : Atlas.Query.SimmonsTowsner Ω)
  (refs : SchemeCitations) (big : ℵ₀ < #Ω)
  (compatible : ∀ a : Subtype (generated root (rebuilt A)), ∀ n (C : SeedAtlas a.val n),
    A a.val n = Option.some C → LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t) ∧
      C.chart ≫ (a.val.family.powers.q n ≫ a.val.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
  (leaf : BranchPath → ℕ → Bool)

include solve ext prime refs big compatible in
theorem scheduled_finishedPower
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (good : root.family.FibreAt ℂ)
    (small : ∀ x d, leaf x d = true → Degree.familyBound (pathFamily root A x).family d)
    (branch : ∀ x, atlasLive root A x → (∃ d, leaf x d = true) ∨
      let a := pathTag root A x
      ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧
        ∃ L, (subfieldAtlas solvers ι empty L).dominates a.val n) :
    ∃ D : ℕ → AtlasFieldDisc K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver,
    let arithmetic := uniformLogMachine (uniformLogReference_of_prime solvers)
    let gen := rebuiltSearchDisc root A arithmetic.solver D ext prime refs big compatible
    let machine := arithmetic.code
    let gate := candidateGate root A solve machine
      (fun a n C => planInput (gen a n C)) (fun a n C => compilePlan C (gen a n C))
    ∃ halt : CanPost (parseCode (pathVerify leaf gate)) [],
      Degree.familyBound root.family (postBound (parseCode (pathVerify leaf gate)) [] halt) := by
  obtain ⟨D,all⟩ := enumerate_subfields K
  let E := fun i => powerSubfieldAtlas solvers ι empty (D i)
  refine ⟨E,prime_finishedDisc root A solve solvers E ext prime refs big compatible leaf correct good small ?_⟩
  intro x hx
  rcases branch x hx with hl | ⟨n,C,h,L,dom⟩
  · exact .inl hl
  obtain ⟨i,hi⟩ := all L
  exact .inr ⟨n,C,h,i,by unfold E; rw [hi]; exact (powerSubfieldAtlas_dominates solvers ι empty L _ _).mpr dom⟩
#print axioms scheduled_finishedPower
end Q473Plus.Effect.FiniteProof


