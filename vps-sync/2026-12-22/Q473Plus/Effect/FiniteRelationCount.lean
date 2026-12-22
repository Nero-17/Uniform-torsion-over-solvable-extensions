import Q473Plus.Effect.MonomialCount
import Q473Plus.Effect.QuotientSpanCertificate
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)
    {Input Rep : Type} (interpret : Rep → Subtype P)

variable [Encodable Input] [Encodable Rep]
  (checks : ∀ a : Subtype P, Option (ProjectionPacket P Input) → ∀ n, ProjectionChecks P a n)

  (bound : Subtype P → Option ℕ)

theorem finite_relation_count
    (charts : ∀ a d, bound a = some d → ∀ b, a.val.family.valid b →
      ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K))
        (s : Fin d → MvPolynomial (Fin n) K)
        (u : Fin d → K) (v : Fin n → Fin d → Fin d → K)
        (x : a.val.family.points b ↪ (Fin n → K)),
        (1 - ∑ j, u j • s j ∈ I) ∧
        (∀ i j, s j * MvPolynomial.X i - ∑ k, v i j k • s k ∈ I) ∧
        ∀ y, ∀ f ∈ I, MvPolynomial.aeval (x y) f = 0)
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
  refine monomial_count P interpret checks bound ?_ represent witness a hb
  intro t d e w hw
  obtain ⟨n,I,s,u,v,x,one,step,vanish⟩ := charts t d e w hw
  obtain ⟨S,span,bd⟩ := quotient_span_certificate I s u v one step
  let ev := fun y => Ideal.Quotient.liftₐ I (MvPolynomial.aeval (x y)) (vanish y)
  refine ⟨_,inferInstance,inferInstance,S,span,bd,⟨⟨ev,?_⟩⟩⟩
  intro y z h
  apply x.injective
  funext i
  have hh := DFunLike.congr_fun h (Ideal.Quotient.mk I (MvPolynomial.X i))
  simpa [ev] using hh
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
