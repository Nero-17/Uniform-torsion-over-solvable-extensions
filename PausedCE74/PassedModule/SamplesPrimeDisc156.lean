import SamplesCandidate154
import SearchHitEnd
import SearchDiscRebuilt
import SearchMachine
import Q473Plus.Effect.PrimeSolved
import Q473Plus.Effect.RealizedSearch

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 3000
variable {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))

variable {Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω]
  (solve : Query K Empty → Bool)
  (solvers : primeSolverReference)

  (D : ℕ → AtlasFieldDisc K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver) (ext : NormalizedExtension) (prime : Atlas.Query.SimmonsTowsner Ω)
  (refs : SchemeCitations) (big : ℵ₀ < #Ω)
  (compatible : ∀ a : Subtype (generated root (rebuilt A)), ∀ n (C : SeedAtlas a.val n),
    A a.val n = Option.some C → LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t) ∧
      C.chart ≫ (a.val.family.powers.q n ≫ a.val.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
  (leaf : BranchPath → ℕ → Bool)

open scoped Classical
include solve D ext prime refs big compatible in
theorem primeSamplesDisc156
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (good : root.family.FibreAt ℂ)
    (small : ∀ x d, leaf x d = true → Degree.familyBound (pathFamily root A x).family d)
    (branch : ∀ x, atlasLive root A x → (∃ d, leaf x d = true) ∨
      let a := pathTag root A x
      ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧
        ∃ i, (D i).dominates a.val n) :
    let arithmetic := uniformLogMachine (uniformLogReference_of_prime solvers)
    let gen := rebuiltSearchDisc root A arithmetic.solver D ext prime refs big compatible
    let machine := arithmetic.code
    let gate := candidateGate root A solve machine
      (fun a n C => planInput (gen a n C)) (fun a n C => compilePlan C (gen a n C))
    ∀ x, atlasLive root A x →
    (∃ d, leaf x d = true) ∨
    ∃ n i v, gate x n i v = true ∧
      let a := pathFamily root A x
      let s := atlasStage A a n i
      ∃ halt : ∀ z : Option (Fin n), CanPost (parseCode (pathVerify leaf gate)) (descendPath x n i z),
        let cost := fun z => postBound (parseCode (pathVerify leaf gate)) (descendPath x n i z) (halt z)
        ∀ b, a.family.valid b →
    ∃ m : ℕ, ∃ e : Fin m ≃ a.family.points b,
      m ≤ max (cost none) (Finset.univ.sup (fun j : Fin n => cost (Option.some j))) ∧
      (∀ j : Fin n, ∀ u : Fin j.val → a.family.points b,
        a.family.powers.good s.V e.toEmbedding (List.ofFn (fun t => (e.symm (u t)).val)).reverse →
        ((Finset.range m).filter (fun y => ¬ a.family.powers.good s.V e.toEmbedding
          ((List.ofFn (fun t => (e.symm (u t)).val) ++ [y]).reverse))).card ≤ cost (Option.some j)) ∧
      (Finset.univ.sup (fun j : Fin n => cost (Option.some j)) < m →
        ¬ a.family.powers.good s.V e.toEmbedding [] ∧
        (a.family.powers.basePart s.V).valid b ∧ m ≤ cost none ∧
        ∀ j ≤ n, ∀ u : Fin j → a.family.points b,
          ¬ a.family.powers.good s.V e.toEmbedding
            (List.ofFn (fun t => (e.symm (u t)).val)).reverse) := by
  let arithmetic := uniformLogMachine (uniformLogReference_of_prime solvers)
  let f := arithmetic.solver
  let gen := rebuiltSearchDisc root A f D ext prime refs big compatible
  have safe (a : Subtype (generated root (rebuilt A))) (n : ℕ) (C : SeedAtlas a.val n)
      (eq : A a.val n = Option.some C) (t : ℕ) (b : RawRequest)
      (hb : gen a n C t = Option.some b) : planValid C Ω f b := by
    letI := (compatible a n C eq).1
    unfold gen rebuiltSearchDisc at hb
    rw [onSeed_eq eq] at hb
    obtain ⟨⟨i,k⟩,_,hk⟩ := Option.bind_eq_some_iff.mp hb
    exact (D i).safe C (compatible a n C eq).2 ext big prime refs k b hk
  let machine := arithmetic.code
  have impl : Implements machine f := arithmetic.implements
  refine fun x hx => ?_
  refine candidateSamples154 root A solve machine f
    (fun a n C => planInput (gen a n C)) (fun a n C => compilePlan C (gen a n C))
    impl big correct leaf _ (fun _ _ _ _ => rfl) (atlasLive root A) ?_ ?_ good small x hx
  · intro x a n C h t u y q hu hy hq
    cases e : gen a n C t with
    | none => simp [planInput,e] at hu
    | some b =>
      have ex : requestPayload b = u := by simpa [planInput,e] using hu
      subst u
      obtain ⟨q',eq,ft,base,U,_,_,dest,avoid⟩ := (safe a n C h t b e).2 y hy
      have eq' : q' = q := by simpa [compilePlan,e,eq] using hq
      subst q
      exact ⟨ft,base,U,dest,avoid⟩
  · intro x hx
    rcases branch x hx with hl | ⟨n,C,h,i,dom⟩
    · exact .inl hl
    let a := pathTag root A x
    letI := (compatible a n C h).1
    obtain ⟨k,b,hk⟩ := (D i).hit C (compatible a n C h).2 ext big prime refs dom
    have hb : gen a n C (Encodable.encode (i,k)) = Option.some b := by
      unfold gen rebuiltSearchDisc
      rw [onSeed_eq h]
      simp only [Encodable.encodek, Option.bind_some]
      exact hk
    have valid := safe a n C h _ b hb
    obtain ⟨out,ho⟩ := valid.1
    obtain ⟨q,hq,ft,base,U,op,ne,dest,_⟩ := valid.2 out ho
    refine .inr ⟨n,C,h,Encodable.encode (i,k),requestPayload b,out,q,?_,ho,?_,
      ft,base,U,op,ne,dest,fun _ ok _ b => .child hx ok b⟩
    · change planInput (gen a n C) (Encodable.encode (i,k)) = Option.some (requestPayload b)
      unfold planInput
      rw [hb] <;> rfl
    · change compilePlan C (gen a n C) (Encodable.encode (i,k)) out = Option.some q
      unfold compilePlan
      rw [hb]
      exact hq

#print axioms primeSamplesDisc156
end Q473Plus.Effect.FiniteProof




