import Q473Plus.Effect.VerifiedCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

structure ProjectionChecks (a : Subtype P) (n : ℕ) where
  V : ∀ i, Set ↥(a.val.family.powers.W i)
  base : Subtype P → Bool
  fibre : Fin n → Subtype P → Bool
  avoids : Bool
  base_iff : ∀ b, base b = true ↔ b.val.family = a.val.family.powers.basePart V
  fibre_iff : ∀ i b, fibre i b = true ↔ b.val.family = a.val.family.powers.fibrePart V i.val
  avoid_iff : avoids = true ↔ ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
    z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ →
    z (IsLocalRing.closedPoint K) ∉ V n

def testStep (a : Subtype P) (checks : ∀ n, ProjectionChecks P a n) :
    Candidate (Subtype P) → Bool
  | .terminal _ => decide (a.val.r = 0 ∨ a.val.d = 0)
  | .projection n b f => (checks n).base b &&
      decide (∀ i : Fin n, (checks n).fibre i (f i) = true) && (checks n).avoids

theorem testStep_sound (a : Subtype P) (checks : ∀ n, ProjectionChecks P a n)
    (s : Candidate (Subtype P)) (ok : testStep P a checks s = true) : geometricStep P a s := by
  cases s with
  | terminal d =>
    simp only [testStep, decide_eq_true_eq] at ok
    exact ok.imp_right Or.inl
  | projection n b f =>
    simp only [testStep, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
    exact ⟨(checks n).V, ((checks n).base_iff b).mp ok.1.1,
      fun i => ((checks n).fibre_iff i (f i)).mp (ok.1.2 i), (checks n).avoid_iff.mp ok.2⟩

theorem testStep_complete (a : Subtype P) (checks : ∀ n, ProjectionChecks P a n)
    (n : ℕ) (b : Subtype P) (f : Fin n → Subtype P)
    (base : b.val.family = a.val.family.powers.basePart (checks n).V)
    (fib : ∀ i, (f i).val.family = a.val.family.powers.fibrePart (checks n).V i.val)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W n,
      z ≫ a.val.family.powers.q n ≫ a.val.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ (checks n).V n) :
    testStep P a checks (.projection n b f) = true := by
  simp only [testStep, Bool.and_eq_true_iff, decide_eq_true_eq]
  exact ⟨⟨((checks n).base_iff b).mpr base, fun i => ((checks n).fibre_iff i (f i)).mpr (fib i)⟩,
    (checks n).avoid_iff.mpr avoid⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

