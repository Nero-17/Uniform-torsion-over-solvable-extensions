import Q473HilbertChartFirstThreeSymplectic
import Q473HilbertResiduePoint
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph

open Q473Plus.Effect.FiniteProof.Extend19

open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety Q473Plus.Cad

def threeValueEmbedding473 (F : Type) [Field F] [CharZero F] : ZMod 3 ↪ F where
  toFun x := (x.val : F)
  inj' := by
    intro x y h
    have eq : x.val = y.val := Nat.cast_injective (R := F) h
    exact (ZMod.natCast_zmod_val x).symm.trans
      ((congrArg (fun n : ℕ => (n : ZMod 3)) eq).trans (ZMod.natCast_zmod_val y))

theorem threeResidueMatrix473 {g d : ℕ} (member : Member g d)
    {R : Type} [CommRing R] [Algebra ℚ R] (v : R →ₐ[ℚ] member.K)
    {T : Scheme.{0}} (chart : Spec (.of R) ⟶ T)
    {I : Type} (left right : I → I → ZMod 3) :
    (∀ i j, left i j = right i j) ↔
      ∀ i j, evaluationToResidue1113 v ((left i j).val : R) =
        evaluationToResidue1113 v ((right i j).val : R) := by
  refine Iff.trans ?_ (hilbert_residue_point1113 member v chart
    (fun i j => ((left i j).val : R)) (fun i j => ((right i j).val : R))).2.2.2
  constructor
  · intro h i j
    rw [h i j]
  · intro h i j
    apply (threeValueEmbedding473 member.K).injective
    change ((left i j).val : member.K) = ((right i j).val : member.K)
    simpa only [map_natCast] using h i j

theorem chartFirstThreeResidue473 {K J A : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d m : ℕ}
    [Encodable (J × Fin d → K)] [Encodable A] [DecidableEq ℂ]
    {gen deg : ℕ} (member : Member gen deg) {R : Type} [CommRing R] [Algebra ℚ R]
    (v : R →ₐ[ℚ] member.K) {T : Scheme.{0}} (chartMap : Spec (.of R) ⟶ T)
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
            (∀ i j, evaluationToResidue1113 v
              ((pair (e (g (Pi.single i 1))) (e (g (Pi.single j 1)))).val : R) =
              evaluationToResidue1113 v ((symplecticEntry 3 i j).val : R)) := by
  obtain ⟨j, bound, prev, rows, dec, ok, row, mem, run, sentence, chart⟩ :=
    chartFirstThreeSymplectic473 (A := A) (m := m) α field rep table a eqs units inputs valid orbit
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
  obtain ⟨codes, e, basis, std, criterion⟩ := samples t
  refine ⟨codes, e, basis, std, ?_⟩
  intro g
  exact (criterion g).trans (threeResidueMatrix473 member v chartMap
    (fun i j : Fin (m+m) => pair (e (g (Pi.single i 1))) (e (g (Pi.single j 1))))
    (fun i j => symplecticEntry 3 i j))

#print axioms chartFirstThreeResidue473
end Q473Plus.Effect.Payload
