import Q473HilbertGeneratedCoeff
import SearchFieldCode

namespace Q473Plus.Effect.Payload
open Q473Plus.Effect.FiniteProof
open Polynomial

variable {K L : Type} [Field K] [NumberField K] [Field L]

theorem hilbert_generated_equation473 (α : K)
    (gen : IntermediateField.adjoin ℚ {α} = ⊤) :
    decodeCoeff (hilbertGeneratedField473 α gen).val = minpoly ℚ α ∧
    aeval α (decodeCoeff (hilbertGeneratedField473 α gen).val) = 0 ∧
    fieldShape (hilbertGeneratedField473 α gen).val = true := by
  have rep := (hilbertGeneratedField473 α gen).property
  refine ⟨rep.1, ?_, fieldShape_of_rep rep⟩
  rw [rep.1]
  exact minpoly.aeval ℚ α

theorem hilbert_coeff_open473 (α : K) (rows : List Coeff) :
    (rows.map (Payload.value α)).prod ≠ 0 ↔
      ∀ c ∈ rows, Payload.value α c ≠ 0 := by
  induction rows with
  | nil => simp
  | cons c cs ih => simp [mul_ne_zero_iff, ih]

theorem hilbert_coeff_open_embedding473 (α : K) (rows : List Coeff) (ι : K →+* L) :
    (rows.map (fun c => ι (Payload.value α c))).prod ≠ 0 ↔
      ∀ c ∈ rows, Payload.value α c ≠ 0 := by
  have h : (rows.map (fun c => ι (Payload.value α c))).prod =
      ι ((rows.map (Payload.value α)).prod) := by
    induction rows with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons, List.prod_cons, map_mul, ih]
  have nz (x : K) : ι x ≠ 0 ↔ x ≠ 0 := by rw [← map_zero ι, ι.injective.ne_iff]
  rw [h, nz, hilbert_coeff_open473]

theorem hilbert_cyclotomic_open473 {N : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ K]
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) (xs : List K) (ι : K →+* L) :
    ∃ rows : List Coeff, rows.map (Payload.value α) = xs ∧
      ((rows.map (fun c => ι (Payload.value α c))).prod ≠ 0 ↔
        ∀ x ∈ xs, x ≠ 0) := by
  classical
  let encodeCoeff := fun x => (Payload.encode α gen x).val
  have left : Payload.value α ∘ encodeCoeff = id :=
    funext fun x => (Payload.encode α gen x).property
  have eq : (xs.map encodeCoeff).map (Payload.value α) = xs := by
    rw [List.map_map, left, List.map_id]
  refine ⟨xs.map encodeCoeff, eq, ?_⟩
  rw [hilbert_coeff_open_embedding473]
  have eval (x : K) : Payload.value α (encodeCoeff x) = x := (Payload.encode α gen x).property
  simp [eval]

#print axioms hilbert_generated_equation473
#print axioms hilbert_cyclotomic_open473
end Q473Plus.Effect.Payload
