import SearchRootCoordinates
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry MvPolynomial
theorem coefficient_ordered_coordinates {K J : Type} [Field K]
    (E : Set (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (coefficientFamily E d).B)
    (hb : (coefficientFamily E d).valid b) :
    ∃ (a : Fin d → K) (encode : (coefficientFamily E d).points b ↪ coefficientFibre E d a),
    ∀ {m : ℕ} (points : Fin m ↪ (coefficientFamily E d).points b)
      (pool : Finset (Fin m)) {l : ℕ} (u : Fin l → ↥pool),
      ∃ xs : List (J × Fin d → K), xs.length = l ∧
        xs = List.ofFn (fun i => (encode (points (u i).val)).val) ∧
        (∀ x ∈ xs, ∃ y : coefficientFibre E d a, y.val = x) ∧
        ∀ i j, (encode (points (u i).val)).val = (encode (points (u j).val)).val ↔
          u i = u j := by
  obtain ⟨a,⟨encode⟩⟩ := coefficient_coordinates E d b hb
  refine ⟨a,encode,?_⟩
  intro m points pool l u
  refine ⟨List.ofFn (fun i => (encode (points (u i).val)).val),
    List.length_ofFn, rfl, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
    exact ⟨encode (points (u i).val), hi⟩
  · intro i j
    constructor
    · intro eq
      exact Subtype.ext (points.injective (encode.injective (Subtype.ext eq)))
    · intro eq
      rw [eq]
#print axioms coefficient_ordered_coordinates
end Q473Plus.Effect.Degree
