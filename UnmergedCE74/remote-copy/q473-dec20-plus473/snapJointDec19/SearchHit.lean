import SearchReach
import Q473Plus.Effect.RealizedTarget
import Q473Plus.Effect.RunCandidate

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))

noncomputable def pathTag (x : BranchPath) : Subtype (generated root (rebuilt A)) :=
  ⟨pathFamily root A x,x,by
    induction x with
    | nil => rfl
    | cons e xs ih =>
      obtain ⟨n,i,b⟩ := e
      rw [Payload.GeometricFamily.Ranked.ChildTags.run,pathFamily,ih]⟩

variable {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  (solve : Query K Empty → Bool)
  {D E B : Type} [Primcodable D] [Primcodable E] [Encodable B]
  (machine : Nat.Partrec.Code) (f : D →. E)
  (input : ∀ a : Subtype (generated root (rebuilt A)), ∀ n,
    SeedAtlas a.val n → B → Option D)
  (output : ∀ a : Subtype (generated root (rebuilt A)), ∀ n,
    (C : SeedAtlas a.val n) → B → E → Option (Query K (Fin C.m)))

noncomputable def candidateGate (x : BranchPath) : ℕ → ℕ → ℕ → Bool :=
  rebuiltTrial root A (rebuiltCheck root A solve
    (fun a n C => runCandidate machine (input a n C) (output a n C))) (pathTag root A x)

variable (impl : Implements machine f) (large : ℵ₀ < #Ω)
  (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
  (leaf : BranchPath → ℕ → Bool)
  (gate : BranchPath → ℕ → ℕ → ℕ → Bool)
  (agree : ∀ x n i v, gate x n i v = candidateGate root A solve machine input output x n i v)
  (live : BranchPath → Prop)

include impl large correct agree in
theorem candidate_hit (x : BranchPath)
    (branch : (∃ d, leaf x d = true) ∨
      let a := pathTag root A x
      ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧
        ∃ t u y q, input a n C t = Option.some u ∧ y ∈ f u ∧ output a n C t y = Option.some q ∧
        let π := a.val.family.powers.q n ≫ a.val.family.t
        LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
        ∃ U : Set ↥(a.val.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
          (∀ (w : Fin C.m → Ω) z, chartPoint C w z → (Atlas.Query.holds id q w ↔ z ∈ U)) ∧
          ∀ i, atlasTest A a.val n i = true → (atlasStage A a.val n i).V n ⊆ U →
            ∀ b, live (descendPath x n i b)) :
    (∃ d, leaf x d = true) ∨ ∃ n i v, gate x n i v = true ∧ ∀ b, live (descendPath x n i b) := by
  rcases branch with h | ⟨n,C,e,t,u,y,q,hu,hy,hq,ft,base,U,op,ne,dest,nextLive⟩
  · exact .inl h
  let a := pathTag root A x
  let target := fun (a : Subtype (generated root (rebuilt A))) (n : ℕ) (C : SeedAtlas a.val n) =>
    runCandidate machine (input a n C) (output a n C)
  obtain ⟨v,hv⟩ := (runCandidate_exact machine f impl (input a n C) (output a n C) q).mpr
    ⟨t,u,y,hu,hy,hq⟩
  letI : LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t) := ft
  obtain ⟨i,ok,yes⟩ := rebuiltCheck_complete root A solve target large correct a n C e
    (a.val.family.powers.q n ≫ a.val.family.t) base v q hv U dest op ne
  have sub := (rebuiltCheck_iff root A solve target large correct a n C e
    (a.val.family.powers.q n ≫ a.val.family.t) base v q hv U dest i).mp yes
  refine .inr ⟨n,i,v,?_,nextLive i ok sub⟩
  rw [agree]
  exact Bool.and_eq_true_iff.mpr ⟨ok,yes⟩

#print axioms candidate_hit
end Q473Plus.Effect.FiniteProof

