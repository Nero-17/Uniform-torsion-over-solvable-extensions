import Q473Plus.Effect.MixedCount
import Q473Plus.Effect.UniformRelations
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial
variable {K : Type} [Field K] (P : Ranked K → Prop)
  {Input Rep : Type} (interpret : Rep → Subtype P)
  [Encodable Input] [Encodable Rep]
  (checks : ∀ a : Subtype P, Option (ProjectionPacket P Input) → ∀ n, ProjectionChecks P a n)
  {R Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω]
  (c : R → K) (one : R) (solve : Query R Empty → Bool)

structure FibreTestData (R : Type) (d : ℕ) where
  l : ℕ
  n : ℕ
  m : ℕ
  base : Query R (Fin l)
  g : Fin m → Formula (R ⊕ Fin l) (Fin n)
  s : Fin d → Formula (R ⊕ Fin l) (Fin n)

variable (data : ∀ _ : Subtype P, ∀ d, FibreTestData R d)

def checkFibre (a : Subtype P) (d : ℕ) : Bool :=
  let q := data a d
  solve (uniformRelations one q.base q.g q.s)

theorem query_relation_count
    (ref : HermannBound Ω) (hc : c one = 1)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (charts : ∀ a d, ∀ b, a.val.family.valid b →
      let q := data a d
      ∃ (x : Fin q.l → Ω) (coords : a.val.family.points b ↪ (Fin q.n → Ω)),
        holds c q.base x ∧
        ∀ y j, aeval (coords y) ((q.g j).poly (familyCoeff c x)) = 0)
    (represent : ∀ a : Subtype P, ∀ (i : ProjectionPacket P Input),
      i.2.2.1.val.family = a.val.family.powers.basePart (checks a (some i) i.1).V →
      (∀ j, (i.2.2.2 j).val.family = a.val.family.powers.fibrePart (checks a (some i) i.1).V j.val) →
      (∃ b, interpret b = i.2.2.1) ∧ ∀ j, ∃ f, interpret f = i.2.2.2 j)
    (witness : ∀ a : Subtype P, 0 < a.val.r → 0 < a.val.d → (∃ d, checkFibre P one solve data a d = true) ∨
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
      (mixedVerify P interpret checks (checkFibre P one solve data)) x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) (mixedRead P interpret (Input := Input))
          (mixedVerify P interpret checks (checkFibre P one solve data)) found) a := by
  refine mixed_count P interpret checks (checkFibre P one solve data) ?_ represent witness a hb
  intro t d ok w hw
  obtain ⟨x,coords,hx,hz⟩ := charts t d w hw
  exact uniformRelations_card ref c one hc solve correct (data t d).base
    (data t d).g (data t d).s ok x hx coords hz
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
