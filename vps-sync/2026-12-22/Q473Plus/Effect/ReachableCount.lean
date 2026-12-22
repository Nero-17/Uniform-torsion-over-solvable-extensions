import Q473Plus.Effect.AffineRelationCount
import Q473Plus.Effect.ChildRank
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query MvPolynomial
section
variable {K : Type} [Field K] (P : Ranked K → Prop)
  {Input Rep : Type} (interpret : Rep → Subtype P)
  [Encodable Input] [Encodable Rep]
  (checks : ∀ a : Subtype P, Option (ProjectionPacket P Input) → ∀ n, ProjectionChecks P a n)
  {R Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω]
  (c : R → K) (one : R) (solve : Query R Empty → Bool)

variable (data : ∀ _ : Subtype P, ∀ d, FibreTestData R d)

def codedCountResult     (a : Subtype P) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    : Prop :=
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure P) (mixedRead P interpret (Input := Input))
      (mixedVerify P interpret checks (checkFibre P one solve data)) x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure P) (Candidate.searched (measure P) (mixedRead P interpret (Input := Input))
          (mixedVerify P interpret checks (checkFibre P one solve data)) found) a

end
variable {K : Type} [Field K] {Input : Type} [Encodable Input]
  (root : Ranked K)
  (children : Ranked K → ∀ n : ℕ, Input → Option (Fin n) → Ranked K)

variable (checks : ∀ a : Subtype (generated root children),
    Option (ProjectionPacket (generated root children) Input) → ∀ n, ProjectionChecks (generated root children) a n)
  {R Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω]
  (c : R → K) (one : R) (solve : Query R Empty → Bool)
  (data : ∀ _ : Subtype (generated root children), ∀ d, FibreTestData R d)

theorem reachable_count
    (ref : HermannBound Ω) (hc : c one = 1)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (charts : ∀ a d, ∀ b, a.val.family.valid b →
      let q := data a d
      let F := a.val.family
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
        (j : Spec (CommRingCat.of A) ⟶ pullback F.π b)
        (_ : IsOpenImmersion j) (w : A) (x : Fin q.n → A) (z : Fin q.l → K),
        j ≫ pullback.snd F.π b = Spec.map (CommRingCat.ofHom (algebraMap K A)) ∧
        (∀ y : F.points b, (pullback.lift y.val (𝟙 _) (y.property.1.trans (Category.id_comp b).symm) :
          Spec (CommRingCat.of K) ⟶ pullback F.π b) (IsLocalRing.closedPoint K) ∈ patchOpen j w) ∧
        Algebra.adjoin K (Set.range x) = ⊤ ∧
        Atlas.Query.holds c q.base (algebraMap K Ω ∘ z) ∧
        ∀ i, aeval x ((q.g i).poly (familyCoeff c z)) = 0)
    (branches : ∀ a : Subtype (generated root children), 0 < a.val.r → 0 < a.val.d →
      (∃ d, (data a d).spans c Ω) ∨
        ∃ n u, (∀ j, Prod.Lex (· < ·) (· < ·) (children a.val n u j).rank a.val.rank) ∧
          (children a.val n u none).family =
            a.val.family.powers.basePart (checks a (some (packet root children a n u)) n).V ∧
          (∀ j, (children a.val n u (some j)).family =
            a.val.family.powers.fibrePart (checks a (some (packet root children a n u)) n).V j.val) ∧
          (checks a (some (packet root children a n u)) n).avoids = true)
    (a : Subtype (generated root children)) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    codedCountResult (generated root children) (interpret root children) checks one solve data a (b := b) := by
  refine affine_relation_count (generated root children) (interpret root children) checks c one solve data ref hc correct
    charts (represent root children checks) ?_ a hb
  intro t hr hd
  rcases branches t hr hd with h | ⟨n,u,drop,base,fib,avoid⟩
  · exact .inl h
  · exact .inr (witness root children checks t n u drop base fib avoid)
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags



