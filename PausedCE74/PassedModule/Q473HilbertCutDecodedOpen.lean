import Q473HilbertCutOpenRows
import Q473HilbertExplicitCoeffRows
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19 Degree
set_option maxHeartbeats 6000000

theorem hilbert_cut_decoded_open473 {K J : Type} [Field K] [NumberField K] [Finite J]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Encodable (J × Fin d → K)]
    {L : Type} [Field L] (ι : K →+* L) (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) (field : Coeff) (rep : Payload.Represents field α)
    {r : ℕ} (e : (J × Fin d) ≃ Fin r) (table : ℕ → List ℚ) (E U : List (EquationCode J))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (P : Set (MvPolynomial J K))
    (equations : ∀ s ∈ E, decodeEquation (chartAtoms α table) s ∈ P)
    (b : Spec (.of K) ⟶ (cutFamily P d).B) (hb : (cutFamily P d).valid b) :
    ∃ (a : Fin d → K) (rows : (cutFamily P d).points b ↪ coefficientFibre P d a),
    ∀ {m : ℕ} (points : Fin m ↪ (cutFamily P d).points b)
      (pool : Finset (Fin m)) {l : ℕ} (u : Fin l → ↥pool),
      ∃ raw : List (List Coeff), raw.length = l ∧
        let xs := raw.map (hilbertReadRow473 α e)
        xs.length = l ∧
        xs = List.ofFn (fun i => (rows (points (u i).val)).val) ∧
        (∀ i j, (rows (points (u i).val)).val = (rows (points (u j).val)).val ↔ u i = u j) ∧
        (∀ x ∈ xs, ∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0) ∧
        ∀ x ∈ xs, (∃ cs : List Coeff, List.Forall₂ (fun s c => ∃ i : Fin d,
          Payload.value α c = MvPolynomial.aeval (Sum.elim a x)
            ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val)) U cs ∧
          (cs.map (fun c => ι (Payload.value α c))).prod ≠ 0) →
          Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
            (Empty.elim : Empty → ℂ) →
          chartOrbitHit α table a E U xs valid orbit code
            (fieldDecision decideAtlas α field rep) = true := by
  obtain ⟨a,rows,ordered⟩ := hilbert_cut_open_rows473 ι α gen field rep table E U valid orbit code P equations b hb
  refine ⟨a,rows,?_⟩
  intro m points pool l u
  obtain ⟨xs,len,order,same,closed,hit⟩ := ordered points pool u
  refine ⟨xs.map (hilbertCoeffRow473 α gen e), by simpa using len, ?_⟩
  have left : hilbertReadRow473 α e ∘ hilbertCoeffRow473 α gen e = id :=
    funext (hilbert_read_coeff_row473 α gen e)
  have eq : (xs.map (hilbertCoeffRow473 α gen e)).map (hilbertReadRow473 α e) = xs := by
    rw [List.map_map, left, List.map_id]
  dsimp only
  rw [eq]
  exact ⟨len,order,same,closed,hit⟩

#print axioms hilbert_cut_decoded_open473
end Q473Plus.Effect.Payload
