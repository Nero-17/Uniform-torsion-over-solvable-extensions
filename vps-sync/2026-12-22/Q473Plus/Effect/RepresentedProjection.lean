import Q473Plus.Effect.PacketProjection
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)
    {Input Rep : Type} (interpret : Rep → Subtype P)

abbrev FinitePacket (Input Rep : Type) := Σ n : ℕ, Input × Rep × (Fin n → Rep)

def unpack (c : FinitePacket Input Rep) : ProjectionPacket P Input :=
  ⟨c.1,c.2.1,interpret c.2.2.1,fun i => interpret (c.2.2.2 i)⟩

theorem represented_projection
    (checks : ∀ a : Subtype P, Option (ProjectionPacket P Input) → ∀ n, ProjectionChecks P a n)
    (a : Subtype P)
    (represent : ∀ (i : ProjectionPacket P Input),
      i.2.2.1.val.family = a.val.family.powers.basePart (checks a (some i) i.1).V →
      (∀ j, (i.2.2.2 j).val.family = a.val.family.powers.fibrePart (checks a (some i) i.1).V j.val) →
      (∃ b, interpret b = i.2.2.1) ∧ ∀ j, ∃ f, interpret f = i.2.2.2 j)
    (witness :
    ∃ (i : ProjectionPacket P Input) (m : ℕ) (x : Smaller (measure P) a) (y : Fin m → Smaller (measure P) a),
        readPacket P a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m ) :
    ∃ (i : FinitePacket Input Rep) (m : ℕ) (x : Smaller (measure P) a) (y : Fin m → Smaller (measure P) a),
        readPacket P a (unpack P interpret i) = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some (unpack P interpret i)) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some (unpack P interpret i)) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some (unpack P interpret i)) m).V m := by
  obtain ⟨⟨n,u,b,f⟩,m,x,y,eq,hb,hf,ha⟩ := witness
  simp only [readPacket, Candidate.projection.injEq] at eq
  rcases eq with ⟨rfl,rfl,h⟩
  have he : f = fun k => (y k).val := eq_of_heq h
  subst f
  obtain ⟨⟨v,hv⟩,hp⟩ := represent ⟨n,u,x.val,fun k => (y k).val⟩ hb hf
  choose w hw using hp
  refine ⟨⟨n,u,v,w⟩,n,x,y,?_⟩
  have hu : unpack P interpret (⟨n,u,v,w⟩ : FinitePacket Input Rep) =
      ⟨n,u,x.val,fun k => (y k).val⟩ := by
    simp only [unpack,hv]
    rw [show (fun k => interpret (w k)) = fun k => (y k).val from funext hw]
  rw [hu]
  exact ⟨rfl,hb,hf,ha⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
