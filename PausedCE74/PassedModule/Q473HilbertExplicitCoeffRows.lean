import Q473HilbertGeneratedCoeff

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

variable {K I : Type} [Field K] [NumberField K] {m : ℕ}

noncomputable def hilbertCoeffRow473 (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    (e : I ≃ Fin m) (x : I → K) : List Coeff := by
  classical
  exact List.ofFn (fun j => (Payload.encode α gen (x (e.symm j))).val)

noncomputable def hilbertReadRow473 (α : K) (e : I ≃ Fin m) (row : List Coeff) (i : I) : K :=
  Payload.value α (row[(e i).val]?.getD [])

theorem hilbert_read_coeff_row473 (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    (e : I ≃ Fin m) :
    Function.LeftInverse (hilbertReadRow473 α e) (hilbertCoeffRow473 α gen e) := by
  classical
  intro x
  funext i
  have hi := (e i).isLt
  simp [hilbertReadRow473, hilbertCoeffRow473, hi] <;> exact
    ((Payload.encode α gen (x (e.symm (e i)))).property.trans (congrArg x (e.symm_apply_apply i)))

noncomputable def hilbertRowEncoding473 (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    (e : I ≃ Fin m) : Encodable (I → K) :=
  Encodable.ofLeftInverse _ _ (hilbert_read_coeff_row473 α gen e)

theorem hilbert_read_presentation473 {n : ℕ} (α : K)
    (gen : IntermediateField.adjoin ℚ {α} = ⊤) (e : I ≃ Fin m)
    (code : (I → K) → PresentationCode K n) (xs : List (I → K)) :
    ((xs.map (hilbertCoeffRow473 α gen e)).map (hilbertReadRow473 α e)).map code =
      xs.map code := by
  have h : hilbertReadRow473 α e ∘ hilbertCoeffRow473 α gen e = id :=
    funext (hilbert_read_coeff_row473 α gen e)
  apply congrArg (List.map code)
  rw [List.map_map, h, List.map_id]

theorem hilbert_coeff_row_first473 (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    (e : I ≃ Fin m) (test : List (I → K) → Bool) (xs : List (I → K))
    (hit : test xs = true) :
    letI : Encodable (I → K) := hilbertRowEncoding473 α gen e
    ∃ i ≤ Encodable.encode xs, (∃ ys : List (I → K),
      (Encodable.decode i : Option (List (I → K))) = some ys ∧ test ys = true) ∧
        ∀ j < i, hilbertListTest473 test j = false := by
  letI : Encodable (I → K) := hilbertRowEncoding473 α gen e
  exact (hilbertListFirst473 test xs hit).2

#print axioms hilbert_read_coeff_row473
#print axioms hilbert_coeff_row_first473
end Q473Plus.Effect.Payload
