import Q473Plus.Effect.RepresentedProjection
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)
    {Input Rep : Type} (interpret : Rep → Subtype P)

variable [Encodable Input] [Encodable Rep]
  (checks : ∀ a : Subtype P, Option (ProjectionPacket P Input) → ∀ n, ProjectionChecks P a n)

def packetRead (a : Subtype P) (i : FinitePacket Input Rep) :=
  readPacket P a (unpack P interpret i)

def packetChecks (a : Subtype P) (i : Option (FinitePacket Input Rep)) :=
  checks a (i.map (unpack P interpret))

theorem represented_count
    (represent : ∀ a : Subtype P, ∀ (i : ProjectionPacket P Input),
      i.2.2.1.val.family = a.val.family.powers.basePart (checks a (some i) i.1).V →
      (∀ j, (i.2.2.2 j).val.family = a.val.family.powers.fibrePart (checks a (some i) i.1).V j.val) →
      (∃ b, interpret b = i.2.2.1) ∧ ∀ j, ∃ f, interpret f = i.2.2.2 j)
    (witness : ∀ a : Subtype P, 0 < a.val.r → 0 < a.val.d →
    ∃ (i : ProjectionPacket P Input) (m : ℕ) (x : Smaller (measure P) a) (y : Fin m → Smaller (measure P) a),
        readPacket P a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m )
    (a : Subtype P) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) (decodeCandidate P (packetRead P interpret (Input := Input)))
      (geometricTest P (decodeCandidate P (packetRead P interpret (Input := Input))) (decodeChecks P (packetChecks P interpret checks))) x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) (decodeCandidate P (packetRead P interpret (Input := Input)))
          (geometricTest P (decodeCandidate P (packetRead P interpret (Input := Input))) (decodeChecks P (packetChecks P interpret checks))) found) a := by
  apply encoded_witness P (packetRead P interpret) (packetChecks P interpret checks) _ a hb
  intro x hr hd
  exact represented_projection P interpret checks x (represent x) (witness x hr hd)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
