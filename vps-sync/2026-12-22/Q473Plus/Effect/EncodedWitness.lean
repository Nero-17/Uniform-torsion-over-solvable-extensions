import Q473Plus.Effect.CountedWitness
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)
    {Code : Type} [Encodable Code] (read : Subtype P → Code → Candidate (Subtype P))
    (checks : ∀ a : Subtype P, Option Code → ∀ n, ProjectionChecks P a n)

def decodeCandidate (a : Subtype P) : ℕ → Candidate (Subtype P)
  | 0 => .terminal 0
  | i+1 =>
    match (Encodable.decode : ℕ → Option Code) i with
    | none => .terminal 0
    | some c => read a c

def decodeChecks (a : Subtype P) (i : ℕ) := checks a ((Encodable.decode : ℕ → Option Code) (i-1))

theorem encoded_witness
    (positive : ∀ a : Subtype P, 0 < a.val.r → 0 < a.val.d →
      ∃ (i : Code) (n : ℕ) (b : Smaller (measure P) a) (f : Fin n → Smaller (measure P) a),
        read a i = .projection n b.val (fun j => (f j).val) ∧
        b.val.val.family = a.val.family.powers.basePart (checks a (some i) n).V ∧
        (∀ j, (f j).val.val.family = a.val.family.powers.fibrePart (checks a (some i) n).V j.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
          z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) n).V n)
    (a : Subtype P) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) (decodeCandidate P read)
      (geometricTest P (decodeCandidate P read) (decodeChecks P checks)) x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) (decodeCandidate P read)
          (geometricTest P (decodeCandidate P read) (decodeChecks P checks)) found) a := by
  have found : ∀ x, ∃ i, Candidate.accepts (measure P) (decodeCandidate P read)
      (geometricTest P (decodeCandidate P read) (decodeChecks P checks)) x i = true := by
    intro x
    by_cases hz : x.val.r = 0 ∨ x.val.d = 0
    · exact ⟨0,by simp [Candidate.accepts, geometricTest, decodeCandidate, testStep, hz, Candidate.decreases]⟩
    obtain ⟨c,n,d,f,hi,hb',hf,ha⟩ := positive x (by omega) (by omega)
    refine ⟨Encodable.encode c + 1,?_⟩
    have eq : decodeCandidate P read x (Encodable.encode c + 1) = .projection n d.val (fun j => (f j).val) := by
      simp [decodeCandidate,hi]
    apply Candidate.projection_accepts (measure P) _ _ x _ n d f eq
    rw [geometricTest,eq]
    simp only [decodeChecks,Nat.add_sub_cancel,Encodable.encodek]
    exact testStep_complete P x _ n d.val (fun j => (f j).val) hb' hf ha
  exact ⟨found,counted_search P _ _ found a hb⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

