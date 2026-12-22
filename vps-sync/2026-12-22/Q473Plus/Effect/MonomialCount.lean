import Q473Plus.Effect.MixedCount
import Q473Plus.Effect.MonomialTerminal
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)
    {Input Rep : Type} (interpret : Rep → Subtype P)

variable [Encodable Input] [Encodable Rep]
  (checks : ∀ a : Subtype P, Option (ProjectionPacket P Input) → ∀ n, ProjectionChecks P a n)

  (bound : Subtype P → Option ℕ)

def terminalBound (a : Subtype P) (d : ℕ) : Bool :=
  decide (0 < a.val.r ∧ 0 < a.val.d ∧ bound a = some d)

theorem terminalBound_spec (a : Subtype P) (d : ℕ) (hr : 0 < a.val.r) (hd : 0 < a.val.d) :
    terminalBound P bound a d = true ↔ bound a = some d := by
  simp [terminalBound,hr,hd]

theorem monomial_count
    (charts : ∀ a d, bound a = some d → ∀ b, a.val.family.valid b →
      ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R)
        (S : Finset R), Submodule.span K (S : Set R) = ⊤ ∧ S.card ≤ d ∧
          Nonempty (a.val.family.points b ↪ (R →ₐ[K] K)))
    (represent : ∀ a : Subtype P, ∀ (i : ProjectionPacket P Input),
      i.2.2.1.val.family = a.val.family.powers.basePart (checks a (some i) i.1).V →
      (∀ j, (i.2.2.2 j).val.family = a.val.family.powers.fibrePart (checks a (some i) i.1).V j.val) →
      (∃ b, interpret b = i.2.2.1) ∧ ∀ j, ∃ f, interpret f = i.2.2.2 j)
    (witness : ∀ a : Subtype P, 0 < a.val.r → 0 < a.val.d → bound a = none →
    ∃ (i : ProjectionPacket P Input) (m : ℕ) (x : Smaller (measure P) a) (y : Fin m → Smaller (measure P) a),
        readPacket P a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m )
    (a : Subtype P) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) (mixedRead P interpret (Input := Input))
      (mixedVerify P interpret checks (terminalBound P bound)) x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) (mixedRead P interpret (Input := Input))
          (mixedVerify P interpret checks (terminalBound P bound)) found) a := by
  refine mixed_count P interpret checks (terminalBound P bound) ?_ represent ?_ a hb
  · intro x d ok
    simp only [terminalBound,decide_eq_true_eq] at ok
    have h := monomial_terminal x d (charts x d ok.2.2)
    exact (h.resolve_left (Nat.ne_of_gt ok.1)).resolve_left (Nat.ne_of_gt ok.2.1)
  · intro x hr hd
    cases he : bound x with
    | none => exact .inr (witness x hr hd he)
    | some d => exact .inl ⟨d,(terminalBound_spec P bound x d hr hd).mpr he⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
