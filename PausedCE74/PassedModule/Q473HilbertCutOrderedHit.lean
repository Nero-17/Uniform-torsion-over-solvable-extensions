import SamplesCutCoordinates65
import Q473HilbertChartSample

namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19 Degree
set_option maxHeartbeats 6000000

theorem hilbert_cut_ordered_hit473 {K J : Type} [Field K] [NumberField K] [Finite J]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Encodable (J × Fin d → K)]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (E U : List (EquationCode J))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (P : Set (MvPolynomial J K))
    (equations : ∀ s ∈ E, decodeEquation (chartAtoms α table) s ∈ P)
    (b : Spec (.of K) ⟶ (cutFamily P d).B) (hb : (cutFamily P d).valid b) :
    ∃ (a : Fin d → K) (rows : (cutFamily P d).points b ↪ coefficientFibre P d a),
    ∀ {m : ℕ} (points : Fin m ↪ (cutFamily P d).points b)
      (pool : Finset (Fin m)) {l : ℕ} (u : Fin l → ↥pool),
      ∃ xs : List (J × Fin d → K), xs.length = l ∧
        xs = List.ofFn (fun i => (rows (points (u i).val)).val) ∧
        (∀ i j, (rows (points (u i).val)).val = (rows (points (u j).val)).val ↔ u i = u j) ∧
        (∀ x ∈ xs, ∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0) ∧
        ∀ x ∈ xs, (∀ s ∈ U, ¬ ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0) →
          Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
            (Empty.elim : Empty → ℂ) →
          chartOrbitHit α table a E U xs valid orbit code
            (fieldDecision decideAtlas α field rep) = true := by
  obtain ⟨a,rows,ordered⟩ := cut_ordered_coordinates65 P d b hb
  refine ⟨a,rows,?_⟩
  intro m points pool l u
  obtain ⟨xs,len,order,mem,same⟩ := ordered points pool u
  have closed : ∀ x ∈ xs, ∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0 := by
    intro x hx s hs i
    obtain ⟨y,rfl⟩ := mem x hx
    exact y.property.2 _ (equations s hs) i
  refine ⟨xs,len,order,same,closed,?_⟩
  intro x hx opened sem
  exact chartOrbitSample473 α field rep table a E U xs valid orbit code x hx
    (closed x hx) (fun s hs => not_forall.mp (opened s hs)) sem xs (Or.inr rfl)
end Q473Plus.Effect.Payload
