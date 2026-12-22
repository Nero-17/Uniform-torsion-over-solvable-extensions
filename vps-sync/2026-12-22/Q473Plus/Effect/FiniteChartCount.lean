import Q473Plus.Effect.FiniteBox
import Q473Plus.Effect.ChildRank
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial
variable {K : Type} [Field K] {Input : Type} [Encodable Input]
    (root : Ranked K)
    (children : Ranked K → ∀ n : ℕ, Input → Option (Fin n) → Ranked K)
  (checks : ∀ a : Subtype (generated root children), Option (ProjectionPacket (generated root children) Input) → ∀ n, ProjectionChecks (generated root children) a n)
  {R Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω]
  (c : R → K) (one : R) (solve : Query R Empty → Bool)

variable (chart : Subtype (generated root children) → BoxChart R)
open CategoryTheory.Limits
theorem finite_chart_count
    (ref : HermannBound Ω) (hc : c one = 1)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (charts : ∀ a, ∀ b, a.val.family.valid b →
      let q := chart a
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
    (witness : ∀ a : Subtype (generated root children), 0 < a.val.r → 0 < a.val.d → (let q := chart a
       ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B)
         (_ : Module.Finite A B) (x : Fin q.n → B),
       ∀ z : Fin q.l → Ω, Atlas.Query.holds c q.base z →
         let I := Ideal.span (Set.range fun j => (q.g j).poly (familyCoeff c z))
         ∃ (u : A →+* Ω) (v : B →+* (MvPolynomial (Fin q.n) Ω ⧸ I)),
           (∀ a, v (algebraMap A B a) = algebraMap Ω _ (u a)) ∧
           ∀ i, v (x i) = Ideal.Quotient.mkₐ Ω I (MvPolynomial.X i)) ∨
    ∃ (i : ProjectionPacket (generated root children) Input) (m : ℕ) (x : Smaller (measure (generated root children)) a) (y : Fin m → Smaller (measure (generated root children)) a),
        readPacket (generated root children) a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m )
    (a : Subtype (generated root children)) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B}
    (hb : a.val.family.valid b) :
    let data := fun a d => (chart a).testData one d
    ∃ found : ∀ x, ∃ i, Candidate.accepts (measure (generated root children)) (mixedRead (generated root children) (interpret root children) (Input := Input))
      (mixedVerify (generated root children) (interpret root children) checks (checkFibre (generated root children) one solve data)) x i = true,
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
        countFamilies (measure (generated root children)) (Candidate.searched (measure (generated root children)) (mixedRead (generated root children) (interpret root children) (Input := Input))
          (mixedVerify (generated root children) (interpret root children) checks (checkFibre (generated root children) one solve data)) found) a := by
  intro data
  refine box_count (generated root children) (interpret root children) checks c one solve chart ref hc correct charts
    (represent root children checks) ?_ a hb
  intro t hr hd
  rcases witness t hr hd with h | h
  · obtain ⟨A,B,_,_,_,_,x,fibres⟩ := h
    exact Or.inl ((chart t).finite_chart c x fibres)
  · exact Or.inr h
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
