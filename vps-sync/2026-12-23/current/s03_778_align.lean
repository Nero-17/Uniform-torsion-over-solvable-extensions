import s03_778_reduce

noncomputable section
namespace Q473Plus.Surface778.Reduction
open Matrix

abbrev Blocks := Fin 2 ⊕ Fin 2

/-- The upper right block of J is -I, so place coordinates 2,3 first. -/
def blockIndex : Blocks ≃ Fin 4 :=
  (Equiv.sumComm (Fin 2) (Fin 2)).trans (finSumFinEquiv (m := 2) (n := 2))

def align (R : Type*) [CommRing R] : (Fin 4 → R) ≃ₗ[R] (Blocks → R) :=
  LinearEquiv.funCongrLeft R R blockIndex

variable {R : Type*} [CommRing R]

theorem align_l0 (x : Fin 4 → R) : align R x (.inl 0) = x 2 := rfl
theorem align_l1 (x : Fin 4 → R) : align R x (.inl 1) = x 3 := rfl
theorem align_r0 (x : Fin 4 → R) : align R x (.inr 0) = x 0 := rfl
theorem align_r1 (x : Fin 4 → R) : align R x (.inr 1) = x 1 := rfl

theorem form_eq_J (x y : Fin 4 → R) :
    form R x y = align R x ⬝ᵥ (Matrix.J (Fin 2) R *ᵥ align R y) := by
  change x 0 * y 2 + x 1 * y 3 - (x 2 * y 0 + x 3 * y 1) = _
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.J, Matrix.one_apply, align_l0, align_l1, align_r0, align_r1] <;> ring

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem align_p (x : Fin 4 → PadicInt ℓ) :
    align (ZMod ℓ) (p ℓ x) = fun i => r ℓ (align (PadicInt ℓ) x i) := rfl

theorem align_symm_r (x : Blocks → PadicInt ℓ) :
    (align (ZMod ℓ)).symm (fun i => r ℓ (x i)) =
      p ℓ ((align (PadicInt ℓ)).symm x) := rfl

end Q473Plus.Surface778.Reduction
