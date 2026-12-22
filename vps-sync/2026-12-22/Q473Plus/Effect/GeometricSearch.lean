import Q473Plus.Effect.ProjectionChecks
import Q473Plus.Effect.RankComplete
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)
    (read : Subtype P → ℕ → Candidate (Subtype P))
    (checks : ∀ a : Subtype P, ℕ → ∀ n, ProjectionChecks P a n)

def geometricTest (a : Subtype P) (i : ℕ) := testStep P a (checks a i) (read a i)

theorem geometric_search
    (zero : ∀ a : Subtype P, a.val.r = 0 ∨ a.val.d = 0 → ∃ i, read a i = .terminal 0)
    (positive : ∀ a : Subtype P, 0 < a.val.r → 0 < a.val.d →
      ∃ (i n : ℕ) (b : Smaller (measure P) a) (f : Fin n → Smaller (measure P) a),
        read a i = .projection n b.val (fun j => (f j).val) ∧
        b.val.val.family = a.val.family.powers.basePart (checks a i n).V ∧
        (∀ j, (f j).val.val.family = a.val.family.powers.fibrePart (checks a i n).V j.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
          z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a i n).V n) :
    ∀ a, ∃ i, Candidate.accepts (measure P) read (geometricTest P read checks) a i = true := by
  intro a
  by_cases hz : a.val.r = 0 ∨ a.val.d = 0
  · obtain ⟨i,hi⟩ := zero a hz
    exact ⟨i,by simp [Candidate.accepts, geometricTest, hi, testStep, hz, Candidate.decreases]⟩
  obtain ⟨i,n,b,f,hi,hb,hf,ha⟩ := positive a (by omega) (by omega)
  refine ⟨i,Candidate.projection_accepts (measure P) read _ a i n b f hi ?_⟩
  rw [geometricTest,hi]
  exact testStep_complete P a _ n b.val (fun j => (f j).val) hb hf ha
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

