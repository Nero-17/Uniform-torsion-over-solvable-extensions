import Q473HilbertThreeCanonicalOrbit
import Q473HilbertChartFirst
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph

open Q473Plus.Effect.FiniteProof.Extend19

theorem chartFirstThreeMarks473 {K J A : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d m : ℕ}
    [Encodable (J × Fin d → K)] [Encodable A] [DecidableEq ℂ]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (eqs units : List (EquationCode J)) (inputs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (hit : chartOrbitHit α table a eqs units inputs valid orbit code
      (fieldDecision decideAtlas α field rep) = true)
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p)) (r : ℕ) :
    let test := fun ys => chartOrbitHit α table a eqs units ys valid orbit code
      (fieldDecision decideAtlas α field rep)
    ∃ j ≤ Encodable.encode inputs, (∀ h < j, hilbertListTest473 test h = false) ∧
      ∃ rows : List (J × Fin d → K), (Encodable.decode j : Option (List (J × Fin d → K))) = some rows ∧
        test rows = true ∧ ∃ row ∈ rows, runFieldChart α table d a eqs units [row] = true ∧
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code row))
          (Empty.elim : Empty → ℂ) ∧
        ∀ (w : HilbertMarkedGeometry (L := ℂ) H u U p families r valid orbit (code row))
          (point : hilbertChartPoints U p ℂ) (labels : Fin (m+m) ≃ w.M),
        letI := w.ag
        let y := H.classify _ (H.fibre (families point.1) point.2)
        ∃ x : Fin n → ℂ, Query.holds (id : K → K) valid x ∧
          w.read x = family ℂ (w.coords y) (w.mark y) ∧
          Query.holds (id : K → K) orbit (Sum.elim x x) ∧
    ∀ (first second : torsionPoints 3 (w.A y) ≃+ (Fin (m+m) → ZMod 3))
      (ζ : ℂ), IsPrimitiveRoot ζ 3 →
    ∀ (pair : torsionPoints 3 (w.A y) →+ torsionPoints 3 (w.A y) →+ ZMod 3)
      (marks : Fin (m+m) → torsionPoints 3 (w.A y)),
    (∀ k, (marks k).val = w.mark y (labels k)) →
    ∀ (decode : A → Fin (m+m) → Fin (m+m) → ZMod 3) (xs : List A),
    threeListFibreCheck473 first second ζ pair marks decode xs = true →
    ∃ i ≤ Encodable.encode xs, ∃ ys : List A,
      (Encodable.decode i : Option (List A)) = some ys ∧ ys ≠ [] ∧
      (∀ j < i, hilbertListTest473 (threeListFibreCheck473 first second ζ pair marks decode) j = false) ∧
      ∀ t : Fin ys.length,
        (∀ k, (second.symm (decode (ys.get t) k)).val = w.mark y (labels k)) ∧
        ∃ e : (Fin (m+m) → ZMod 3) ≃+ torsionPoints 3 (w.A y),
          (∀ k, (e (Pi.single k 1)).val = w.mark y (labels k)) ∧
          ∀ a b, pair (e a) (e b) =
            ∑ k, a k * (∑ j, b j * symplecticEntry 3 k j) := by
  obtain ⟨j, bound, prev, rows, dec, ok, row, mem, run, sentence, _⟩ :=
    chartOrbitHit_first473 α field rep table a eqs units inputs valid orbit code hit U p q
      (H.maps U p families)
  refine ⟨j, bound, prev, rows, dec, ok, row, mem, run, sentence, ?_⟩
  intro w point labels
  letI := w.ag
  let y := H.classify _ (H.fibre (families point.1) point.2)
  obtain ⟨x, v, lx, lv, rx, rv, unique, _, read⟩ :=
    HilbertMarkedGeometry.threeCanonicalOrbit473 (A := A) H u U p families r valid orbit
      (code row) w y y labels
  have same : v = x := unique v lv rv
  subst v
  have related : Query.holds (id : K → K) orbit (Sum.elim x x) := by
    apply (w.orbitTest x x).mpr
    refine ⟨1, 1, one_mul _, one_mul _, lx, lx, ?_⟩
    funext i
    simp [hilbertPush, Function.comp_def]
  refine ⟨x, lx, rx, related, ?_⟩
  intro first second ζ primitive pair marks marked decode xs accepted
  exact (read related first second ζ primitive pair marks marked decode xs accepted).2.2.2

#print axioms chartFirstThreeMarks473
end Q473Plus.Effect.Payload
