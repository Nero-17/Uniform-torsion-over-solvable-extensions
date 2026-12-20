import SearchEffective23AtlasDecode
namespace Q473Plus.Effect.Payload
open Atlas
variable {K : Type} [Field K] {n : ℕ} (α : K)

def atlasReadRow23 : List (Formula Coeff (Fin n)) → List (Formula K (Fin n))
  | [] => []
  | x :: xs => atlasCoefficients (value α) x :: atlasReadRow23 xs

theorem atlasReadRow_map23 (xs : List (Formula Coeff (Fin n))) :
    atlasReadRow23 α xs = xs.map (atlasCoefficients (value α)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [atlasReadRow23,ih,List.map_cons]

theorem atlasReadRow_index23 (xs : List (Formula Coeff (Fin n))) (j : ℕ) :
    (atlasReadRow23 α xs)[j]? = xs[j]?.map (atlasCoefficients (value α)) := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ k => exact ih k

theorem atlasRows_recover23 (code : ℕ) (E : Fin n → List (Formula K (Fin n)))
    (h : atlasDecode α code = some E) :
    ∃ rows : ProjectiveAtlasCode n, Encodable.decode code = some rows ∧
      ∀ i, atlasReadRow23 α (rows i) = E i ∧ (rows i).length = (E i).length ∧
        ∀ j : ℕ, (E i)[j]? = (rows i)[j]?.map (atlasCoefficients (value α)) := by
  obtain ⟨rows,hd,hr⟩ := (atlasDecode_rows23 α code E).mp h
  refine ⟨rows,hd,fun i => ?_⟩
  have e := (atlasReadRow_map23 α (rows i)).trans (hr i)
  refine ⟨e,?_,fun j => ?_⟩
  · rw [← hr i,List.length_map]
  · rw [← e,atlasReadRow_index23]

#print axioms atlasRows_recover23
end Q473Plus.Effect.Payload
