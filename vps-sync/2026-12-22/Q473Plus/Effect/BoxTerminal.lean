import Q473Plus.Effect.BoxChart
import Q473Plus.Effect.AffineRelationCount
import Q473Plus.Effect.ExtendedFibreCoordinates
import Q473Plus.Effect.SpanningRelationCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial
variable {K : Type} [Field K] (P : Ranked K → Prop)
  {Input Rep : Type} (interpret : Rep → Subtype P)
  [Encodable Input] [Encodable Rep]
  (checks : ∀ a : Subtype P, Option (ProjectionPacket P Input) → ∀ n, ProjectionChecks P a n)
  {R Ω : Type} [Field Ω] [Algebra K Ω] [Infinite Ω]
  (c : R → K) (one : R) (solve : Query R Empty → Bool)

variable (chart : Subtype P → BoxChart R)
open CategoryTheory.Limits
theorem box_terminal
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
: 
    let data := fun a d => (chart a).testData one d
    (∀ a d, checkFibre P one solve data a d = true → ∀ b, a.val.family.valid b →
      Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤ d) ∧
    (∀ a, (∃ D, (chart a).boundedEquations c Ω D) →
      ∃ d, checkFibre P one solve data a d = true) := by
  intro data
  constructor
  · intro t d ok w hw
    obtain ⟨A,_,_,j,_,v,x,z,hj,cover,full,hz,zero⟩ := charts t w hw
    obtain ⟨e,he⟩ := extended_fibre_coordinates (Ω := Ω) t.val.family w j hj v cover x full
      c z (data t d).g zero
    exact uniformRelations_card ref c one hc solve correct (data t d).base
      (data t d).g (data t d).s ok (algebraMap K Ω ∘ z) hz e he
  · rintro t ⟨D,hD⟩
    exact ⟨_,checkFibre_complete P c one solve data ref hc correct t _
      ((chart t).terminal c one hc D hD)⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
