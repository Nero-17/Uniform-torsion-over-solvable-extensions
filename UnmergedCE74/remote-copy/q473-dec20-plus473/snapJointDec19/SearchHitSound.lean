import SearchHit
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
theorem candidate_cut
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
    (x : BranchPath) (n i v : ℕ) (h : gate x n i v = true) :
      let a := pathFamily root A x
      atlasTest A a n i = true ∧
      ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
        z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ (atlasStage A a n i).V n := by
  let a := pathTag root A x
  let target := fun (a : Subtype (generated root (rebuilt A))) (n : ℕ) (C : SeedAtlas a.val n) =>
    runCandidate machine (input a n C) (output a n C)
  rw [agree] at h
  change (atlasTest A a.val n i && rebuiltCheck root A solve target a n i v) = true at h
  obtain ⟨ok,yes⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨ok,?_⟩
  cases e : A a.val n with
  | none => simp [rebuiltCheck,e] at yes
  | some C =>
    cases hv : target a n C v with
    | none => simp [rebuiltCheck,e,hv] at yes
    | some q =>
      obtain ⟨t,u,y,hu,hy,hq⟩ := (runCandidate_exact machine f impl
        (input a n C) (output a n C) q).mp ⟨v,hv⟩
      obtain ⟨ft,base,U,dest,avoid⟩ := safe x n C e t u y q hu hy hq
      letI : LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t) := ft
      have sub := (rebuiltCheck_iff root A solve target large correct a n C e
        (a.val.family.powers.q n ≫ a.val.family.t) base v q hv U dest i).mp yes
      exact fun z hz hm => avoid z hz (sub hm)

#print axioms candidate_cut
end Q473Plus.Effect.FiniteProof

