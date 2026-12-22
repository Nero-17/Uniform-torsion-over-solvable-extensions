import Q473Plus.Effect.GeometricSearch
import Q473Plus.Effect.StepSearch
import Q473Plus.Effect.DescendedStep
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)
    (read : Subtype P → ℕ → Candidate (Subtype P))
    (checks : ∀ a : Subtype P, ℕ → ∀ n, ProjectionChecks P a n)

theorem enumerated_search
    (zero : ∀ a : Subtype P, a.val.r = 0 ∨ a.val.d = 0 → ∃ i, read a i = .terminal 0)
    (encode : ∀ a n b f, geometricStep P a (.projection n b f) →
      ∃ i, read a i = .projection n b f ∧
        b.val.family = a.val.family.powers.basePart (checks a i n).V ∧
        (∀ j, (f j).val.family = a.val.family.powers.fibrePart (checks a i n).V j.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
          z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a i n).V n)
    (positive : ∀ a : Subtype P, 0 < a.val.r → 0 < a.val.d →
      ∃ n b f, geometricStep P a (.projection n b f) ∧
        Candidate.decreases (measure P) a (.projection n b f) = true) :
    ∀ a, ∃ i, Candidate.accepts (measure P) read (geometricTest P read checks) a i = true := by
  intro a
  by_cases hz : a.val.r = 0 ∨ a.val.d = 0
  · obtain ⟨i,hi⟩ := zero a hz
    refine ⟨i,Candidate.terminal_accepts (measure P) read _ a i 0 hi ?_⟩
    simp [geometricTest, hi, testStep, hz]
  obtain ⟨n,b,f,g,drop⟩ := positive a (by omega) (by omega)
  obtain ⟨i,hi,hb,hf,ha⟩ := encode a n b f g
  refine ⟨i,?_⟩
  rw [Candidate.accepts,geometricTest,hi,Bool.and_eq_true_iff]
  exact ⟨testStep_complete P a _ n b f hb hf ha,drop⟩

theorem counted_search
    (found : ∀ a, ∃ i, Candidate.accepts (measure P) read (geometricTest P read checks) a i = true)
    (a : Subtype P) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
      countFamilies (measure P) (Candidate.searched (measure P) read (geometricTest P read checks) found) a :=
  verified_count P read _ found (fun x i => testStep_sound P x (checks x i) (read x i)) a hb
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

