import Q473HilbertCoeffOpen
import Q473HilbertCutOrderedHit
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19 Degree
set_option maxHeartbeats 6000000

theorem hilbert_open_list_witness473 {K L S : Type} [Field K] [NumberField K] [Field L]
    (ι : K →+* L) (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    {d : ℕ} (U : List S) (v : S → Fin d → K) :
    (∀ s ∈ U, ¬ ∀ i, v s i = 0) ↔
      ∃ cs : List Coeff, List.Forall₂ (fun s c => ∃ i, Payload.value α c = v s i) U cs ∧
        (cs.map (fun c => ι (Payload.value α c))).prod ≠ 0 := by
  classical
  induction U with
  | nil =>
    exact ⟨fun _ => ⟨[], .nil, by simp⟩, fun _ s h => by simp at h⟩
  | cons s U ih =>
    constructor
    · intro h
      obtain ⟨i,hi⟩ := not_forall.mp (h s (by simp))
      obtain ⟨cs,hcs,hn⟩ := ih.mp (fun t ht => h t (List.mem_cons_of_mem _ ht))
      let c := Payload.encode α gen (v s i)
      refine ⟨c.val :: cs, .cons ⟨i,c.property⟩ hcs, ?_⟩
      rw [hilbert_coeff_open_embedding473] at hn ⊢
      simpa only [List.forall_mem_cons, c.property] using And.intro hi hn
    · rintro ⟨cs,hcs,hn⟩
      cases hcs with
      | @cons _ c _ tail head rest =>
        obtain ⟨i,hi⟩ := head
        rw [hilbert_coeff_open_embedding473, List.forall_mem_cons] at hn
        have ht := ih.mpr ⟨tail, rest, (hilbert_coeff_open_embedding473 α tail ι).mpr hn.2⟩
        rw [List.forall_mem_cons]
        exact ⟨fun h => hn.1 (hi.trans (h i)), ht⟩

theorem hilbert_cut_open_rows473 {K J : Type} [Field K] [NumberField K] [Finite J]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Encodable (J × Fin d → K)]
    {L : Type} [Field L] (ι : K →+* L) (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) (field : Coeff) (rep : Payload.Represents field α)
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
        ∀ x ∈ xs, (∃ cs : List Coeff, List.Forall₂ (fun s c => ∃ i : Fin d,
          Payload.value α c = MvPolynomial.aeval (Sum.elim a x)
            ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val)) U cs ∧
          (cs.map (fun c => ι (Payload.value α c))).prod ≠ 0) →
          Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
            (Empty.elim : Empty → ℂ) →
          chartOrbitHit α table a E U xs valid orbit code
            (fieldDecision decideAtlas α field rep) = true := by
  obtain ⟨a,rows,ordered⟩ := hilbert_cut_ordered_hit473 α field rep table E U valid orbit code P equations b hb
  refine ⟨a,rows,?_⟩
  intro m points pool l u
  obtain ⟨xs,len,order,same,closed,hit⟩ := ordered points pool u
  refine ⟨xs,len,order,same,closed,?_⟩
  intro x hx cert sem
  exact hit x hx ((hilbert_open_list_witness473 ι α gen U (fun s (i : Fin d) =>
    MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val))).mpr cert) sem

#print axioms hilbert_cut_open_rows473
end Q473Plus.Effect.Payload
