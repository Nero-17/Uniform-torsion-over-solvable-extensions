import SearchHitSound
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


include impl large correct agree in
theorem candidate_finished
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
    (start : live []) :
    ∃ halt : CanPost (parseCode (pathVerify leaf gate)) [],
      Degree.familyBound root.family (postBound (parseCode (pathVerify leaf gate)) [] halt) := by
  have cut := candidate_cut root A solve machine f input output impl large correct gate agree safe
  have hit := fun x hx => candidate_hit root A solve machine f input output impl large correct
    leaf gate agree live x (branch x hx)
  exact ⟨reachable_halts root A leaf gate cut live hit [] start,
    reachable_result root A leaf gate good small cut live hit start⟩

#print axioms candidate_finished
end Q473Plus.Effect.FiniteProof
