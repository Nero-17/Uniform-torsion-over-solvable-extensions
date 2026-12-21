import HilbertAllMarks
import Q473HilbertChartFirstThreeMarks
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph

open Q473Plus.Effect.FiniteProof.Extend19

theorem chartFirstThreeSymplectic473 {K J A : Type} [Field K] [NumberField K]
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
          (∀ i j, pair (marks i) (marks j) = symplecticEntry 3 i j) ∧
          ∀ g : (Fin (m+m) → ZMod 3) ≃+ (Fin (m+m) → ZMod 3),
            (∀ a b, pair (e (g a)) (e (g b)) = pair (e a) (e b)) ↔
            (∀ i j, pair (e (g (Pi.single i 1))) (e (g (Pi.single j 1))) =
              symplecticEntry 3 i j) := by
  obtain ⟨j, bound, prev, rows, dec, ok, row, mem, run, sentence, chart⟩ :=
    chartFirstThreeMarks473 (A := A) (m := m) α field rep table a eqs units inputs valid orbit
      code hit H u U p families r
  refine ⟨j, bound, prev, rows, dec, ok, row, mem, run, sentence, ?_⟩
  intro w point labels
  letI := w.ag
  obtain ⟨x, legal, read, related, fibre⟩ := chart w point labels
  refine ⟨x, legal, read, related, ?_⟩
  intro first second ζ primitive pair marks marked decode xs accepted
  obtain ⟨i, hi, ys, hys, ne, before, samples⟩ :=
    fibre first second ζ primitive pair marks marked decode xs accepted
  refine ⟨i, hi, ys, hys, ne, before, ?_⟩
  intro t
  obtain ⟨codes, e, basis, form⟩ := samples t
  have std (k l : Fin (m+m)) :
      pair (e (Pi.single k 1)) (e (Pi.single l 1)) = symplecticEntry 3 k l := by
    rw [form]
    simp [Pi.single_apply]
  have same (k : Fin (m+m)) : e (Pi.single k 1) = marks k :=
    Subtype.ext ((basis k).trans (marked k).symm)
  refine ⟨codes, e, basis, ?_, ?_⟩
  · intro k l
    rw [← same k, ← same l]
    exact std k l
  intro g
  constructor
  · intro h k l
    rw [h, std]
  intro h a b
  have extend (f g' : (Fin (m+m) → ZMod 3) →+ ZMod 3)
      (agree : ∀ k, f (Pi.single k 1) = g' (Pi.single k 1)) :
      ∀ v, f v = g' v :=
    Q473Plus.Effect.RankTables.hilbert_all_marks f g' (AddMonoidHom.id _) agree
  let changed := (g.trans e).toAddMonoidHom
  have column (k : Fin (m+m)) :
      pair (changed (Pi.single k 1)) (changed b) = pair (e (Pi.single k 1)) (e b) := by
    apply extend ((pair (changed (Pi.single k 1))).comp changed)
      ((pair (e (Pi.single k 1))).comp e.toAddMonoidHom) _ b
    intro l
    exact (h k l).trans (std k l).symm
  exact extend ((pair.flip (changed b)).comp changed)
    ((pair.flip (e b)).comp e.toAddMonoidHom) column a

#print axioms chartFirstThreeSymplectic473
end Q473Plus.Effect.Payload
