import SamplesAllTuples109
import Q473SamplesStagePrefixPool
import SearchHitEnd
import Q473Plus.Effect.RealizedTarget
import Q473Plus.Effect.RunCandidate

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [Encodable K] [DecidableEq K]
  (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))

variable {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  (solve : Query K Empty → Bool)
  {D E B : Type} [Primcodable D] [Primcodable E] [Encodable B]
  (machine : Nat.Partrec.Code) (f : D →. E)
  (input : ∀ a : Subtype (generated root (rebuilt A)), ∀ n,
    SeedAtlas a.val n → B → Option D)
  (output : ∀ a : Subtype (generated root (rebuilt A)), ∀ n,
    (C : SeedAtlas a.val n) → B → E → Option (Query K (Fin C.m)))

variable (impl : Implements machine f) (large : ℵ₀ < #Ω)
  (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
  (leaf : BranchPath → ℕ → Bool)
  (gate : BranchPath → ℕ → ℕ → ℕ → Bool)
  (agree : ∀ x n i v, gate x n i v = candidateGate root A solve machine input output x n i v)
  (live : BranchPath → Prop)


open scoped Classical
include impl large correct agree in
theorem candidateSamples154
    (safe : ∀ x : BranchPath,
      let a := pathTag root A x
      ∀ n (C : SeedAtlas a.val n), A a.val n = Option.some C →
      ∀ t u y q, input a n C t = Option.some u → y ∈ f u → output a n C t y = Option.some q →
        let π := a.val.family.powers.q n ≫ a.val.family.t
        LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
        ∃ U : Set ↥(a.val.family.powers.W n),
          (∀ (w : Fin C.m → Ω) z, chartPoint C w z → (Atlas.Query.holds id q w ↔ z ∈ U)) ∧
          ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
            z ≫ π = 𝟙 _ → z (IsLocalRing.closedPoint K) ∉ U)
    (branch : ∀ x, live x → (∃ d, leaf x d = true) ∨
      let a := pathTag root A x
      ∃ (n : ℕ) (C : SeedAtlas a.val n), A a.val n = Option.some C ∧
        ∃ t u y q, input a n C t = Option.some u ∧ y ∈ f u ∧ output a n C t y = Option.some q ∧
        let π := a.val.family.powers.q n ≫ a.val.family.t
        LocallyOfFiniteType π ∧ C.chart ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K C.R)) ∧
        ∃ U : Set ↥(a.val.family.powers.W n), IsOpen U ∧ U.Nonempty ∧
          (∀ (w : Fin C.m → Ω) z, chartPoint C w z → (Atlas.Query.holds id q w ↔ z ∈ U)) ∧
          ∀ i, atlasTest A a.val n i = true → (atlasStage A a.val n i).V n ⊆ U →
            ∀ b, live (descendPath x n i b))
    (good : root.family.FibreAt ℂ)
    (small : ∀ x d, leaf x d = true → Degree.familyBound (pathFamily root A x).family d)
    (x : BranchPath) (hx : live x) :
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
  have cut := candidate_cut root A solve machine f input output impl large correct gate agree safe
  have hit := fun x hx => candidate_hit root A solve machine f input output impl large correct
    leaf gate agree live x (branch x hx)
  rcases hit x hx with stop | ⟨n,i,v,pass,children⟩
  · exact Or.inl stop
  refine Or.inr ⟨n,i,v,pass,?_⟩
  intro a s
  refine ⟨fun z => reachable_halts root A leaf gate cut live hit _ (children z),?_⟩
  intro cost b hb
  obtain ⟨ok,avoid⟩ := cut x n i v pass
  have h : s.Valid := atlasStage_sound A _ _ _ ok
  have cap : ∀ z k, (s.actualLabels h (Option.some z)).family.occurs k → k ≤ cost z := by
    intro z
    have child : Degree.familyBound (pathFamily root A (descendPath x n i z)).family (cost z) :=
      post_result _ (pathFamily root A) (path_safe root A leaf gate good small cut) (descendPath x n i z) (reachable_halts root A leaf gate cut live hit _ (children z))
    rw [path_labels root A x n i ok z] at child
    rintro k ⟨q,hq,⟨emb⟩⟩
    obtain ⟨fin,le⟩ := child q hq
    letI : Finite ((s.actualLabels h (Option.some z)).family.points q) := fin
    exact (by simpa using Nat.card_le_card_of_injective emb emb.injective :
      k ≤ Nat.card ((s.actualLabels h (Option.some z)).family.points q)).trans le
  obtain ⟨m,e,smallM,down⟩ := allTuples109 s h avoid cost cap hb
  refine ⟨m,e,smallM,?_,?_⟩
  · intro j u live
    exact cap (Option.some j) _ (s.orderedPrefixPool h e.toEmbedding hb j (fun t => e.symm (u t)) live)
  intro large
  obtain ⟨valid,base,all⟩ := down large
  refine ⟨?_,valid,base,fun j hj u => (all j hj u).2⟩
  simpa using (all 0 (Nat.zero_le n) (fun j => Fin.elim0 j)).2

#print axioms candidateSamples154
end Q473Plus.Effect.FiniteProof



