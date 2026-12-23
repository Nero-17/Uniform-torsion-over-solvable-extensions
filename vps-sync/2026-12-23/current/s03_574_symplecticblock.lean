import Mathlib

noncomputable section
namespace Q473.SymplecticBlock574
open Matrix

abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
abbrev Small (n ℓ : ℕ) [Fact ℓ.Prime] := Matrix (Fin n) (Fin n) (PadicInt ℓ)
abbrev Big (n ℓ : ℕ) [Fact ℓ.Prime] := Matrix (Idx n) (Idx n) (PadicInt ℓ)

variable {n ℓ : ℕ} [Fact ℓ.Prime]

def J (n ℓ : ℕ) [Fact ℓ.Prime] : Big n ℓ :=
  fromBlocks (0 : Small n ℓ) (1 : Small n ℓ) (-1 : Small n ℓ) (0 : Small n ℓ)

def B (A : (Small n ℓ)ˣ) : Big n ℓ :=
  fromBlocks A.val 0 0 (A⁻¹).valᵀ

theorem preserves (A : (Small n ℓ)ˣ) :
    (B A)ᵀ * J n ℓ * B A = J n ℓ := by
  have h : (A⁻¹).val * A.val = 1 := Units.inv_mul A
  simp [B, J, fromBlocks_transpose, fromBlocks_multiply, ← transpose_mul, h]

theorem B_one : B (1 : (Small n ℓ)ˣ) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [B, Matrix.one_apply]

theorem B_mul (A D : (Small n ℓ)ˣ) : B (A * D) = B A * B D := by
  simp [B, fromBlocks_multiply, transpose_mul]

def blockUnit (A : (Small n ℓ)ˣ) : (Big n ℓ)ˣ where
  val := B A
  inv := B (A⁻¹)
  val_inv := by rw [← B_mul, mul_inv_cancel, B_one]
  inv_val := by rw [← B_mul, inv_mul_cancel, B_one]

theorem closed_mul {U V : Big n ℓ}
    (hu : Uᵀ * J n ℓ * U = J n ℓ) (hv : Vᵀ * J n ℓ * V = J n ℓ) :
    (U * V)ᵀ * J n ℓ * (U * V) = J n ℓ := by
  rw [transpose_mul]
  calc
    _ = Vᵀ * (Uᵀ * J n ℓ * U) * V := by simp only [mul_assoc]
    _ = _ := by rw [hu, hv]

def symp (n ℓ : ℕ) [Fact ℓ.Prime] : Subgroup (Big n ℓ)ˣ where
  carrier := {U | U.valᵀ * J n ℓ * U.val = J n ℓ}
  one_mem' := by change (1 : Big n ℓ)ᵀ * J n ℓ * 1 = J n ℓ; simp
  mul_mem' := fun hu hv => closed_mul hu hv
  inv_mem' := by
    intro U hu
    change U.valᵀ * J n ℓ * U.val = J n ℓ at hu
    change (U⁻¹).valᵀ * J n ℓ * (U⁻¹).val = J n ℓ
    have e : U.val * (U⁻¹).val = 1 := Units.mul_inv U
    calc
      _ = (U⁻¹).valᵀ * (U.valᵀ * J n ℓ * U.val) * (U⁻¹).val := by rw [hu]
      _ = (U.val * (U⁻¹).val)ᵀ * J n ℓ * (U.val * (U⁻¹).val) := by
        simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [e]; simp

def embedding (n ℓ : ℕ) [Fact ℓ.Prime] : (Small n ℓ)ˣ →* symp n ℓ where
  toFun A := ⟨blockUnit A, preserves A⟩
  map_one' := Subtype.ext (Units.ext B_one)
  map_mul' A D := Subtype.ext (Units.ext (B_mul A D))

theorem embedding_injective : Function.Injective (embedding n ℓ) := by
  intro A D h
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact congrArg (fun U : symp n ℓ => U.val.val (Sum.inl i) (Sum.inl j)) h

theorem reduced_action (A : (Small n ℓ)ˣ) (v w : Fin n → ZMod ℓ) :
    ((B A).map (PadicInt.toZMod (p := ℓ))).mulVec (Sum.elim v w) =
      Sum.elim ((A.val.map (PadicInt.toZMod (p := ℓ))).mulVec v)
        (((A⁻¹).valᵀ.map (PadicInt.toZMod (p := ℓ))).mulVec w) := by
  funext i
  cases i <;> simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

end Q473.SymplecticBlock574
