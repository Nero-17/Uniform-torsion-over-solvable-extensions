import Q473Plus.Effect.EnumeratedSearch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)
    (read : Subtype P → ℕ → Candidate (Subtype P))
    (checks : ∀ a : Subtype P, ℕ → ∀ n, ProjectionChecks P a n)

theorem counted_projection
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
        Candidate.decreases (measure P) a (.projection n b f) = true)
    (a : Subtype P) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
      countFamilies (measure P) (Candidate.searched (measure P) read (geometricTest P read checks) (enumerated_search P read checks zero encode positive)) a :=
  counted_search P read checks (enumerated_search P read checks zero encode positive) a hb
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

