import Mathlib
noncomputable section
namespace Q473Plus.Lie.Primes
variable {N : Type} [Fintype N] [DecidableEq N] {n : ℕ} {d : Fin n → ℕ}
    {E : Subalgebra ℂ (Matrix N N ℂ)}
    (φ : E ≃ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ)

private def unitIn (i : Fin n) (a b : Fin (d i)) : E :=
  φ.symm (Pi.single i (Matrix.single a b 1))

def fibreUnit (i : Fin n) (a b : Fin (d i)) : Matrix N N ℂ := (unitIn φ i a b).val

theorem fibreUnit_mem (i : Fin n) (a b : Fin (d i)) : fibreUnit φ i a b ∈ E :=
  (unitIn φ i a b).property

private theorem unitIn_eq (i : Fin n) (a b : Fin (d i)) :
    φ (unitIn φ i a b) = Pi.single i (Matrix.single a b 1) := φ.apply_symm_apply _

theorem fibreUnit_ne_zero (i : Fin n) (a b : Fin (d i)) : fibreUnit φ i a b ≠ 0 := by
  intro h
  have hz : unitIn φ i a b = 0 := Subtype.ext h
  have he := congrArg (fun y : E => φ y i a b) hz
  simp [unitIn_eq] at he

theorem fibreUnit_mul (i : Fin n) (a b c : Fin (d i)) :
    fibreUnit φ i a b * fibreUnit φ i b c = fibreUnit φ i a c := by
  change (unitIn φ i a b * unitIn φ i b c : E).val = _
  apply congrArg Subtype.val
  apply φ.injective
  rw [map_mul, unitIn_eq, unitIn_eq, unitIn_eq]
  funext k
  by_cases hk : k = i
  · subst k
    simp [Matrix.single_mul_single_same]
  · simp [Pi.single_eq_of_ne hk]

theorem fibreUnit_off (i j : Fin n) (hij : i ≠ j) (a : Fin (d i)) (b : Fin (d j))
    (X : Matrix N N ℂ) (hX : X ∈ E) :
    fibreUnit φ i a a * X * fibreUnit φ j b b = 0 := by
  change (unitIn φ i a a * (⟨X,hX⟩ : E) * unitIn φ j b b : E).val = (0 : E).val
  apply congrArg Subtype.val
  apply φ.injective
  rw [map_mul, map_mul, unitIn_eq, unitIn_eq, map_zero]
  funext k
  by_cases hk : k = i
  · subst k
    simp [Pi.single_eq_of_ne hij]
  · simp [Pi.single_eq_of_ne hk]

theorem fibreUnit_same (i : Fin n) (a b : Fin (d i))
    (X : Matrix N N ℂ) (hX : X ∈ E) :
    ∃ c : ℂ, fibreUnit φ i a a * X * fibreUnit φ i b b = c • fibreUnit φ i a b := by
  let c := φ ⟨X,hX⟩ i a b
  refine ⟨c, ?_⟩
  change (unitIn φ i a a * (⟨X,hX⟩ : E) * unitIn φ i b b : E).val =
    (c • unitIn φ i a b : E).val
  apply congrArg Subtype.val
  apply φ.injective
  rw [map_mul, map_mul, unitIn_eq, unitIn_eq, map_smul, unitIn_eq]
  funext k
  by_cases hk : k = i
  · subst k
    ext u v
    by_cases hu : a = u <;> by_cases hv : b = v <;>
      simp [Matrix.mul_apply, Matrix.single_apply, c, hu, hv]
  · simp [Pi.single_eq_of_ne hk]

theorem fibreUnit_sum : (∑ i, ∑ a, fibreUnit φ i a a) = 1 := by
  have h : (∑ i, ∑ a, unitIn φ i a a) = 1 := by
    apply φ.injective
    simp only [map_sum, unitIn_eq, map_one]
    funext k
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · ext u v
      simp only [Pi.single_eq_same, Matrix.sum_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single u]
      · simp [Matrix.one_apply]
      · intro w _ hw
        simp [hw]
      · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  simpa [fibreUnit] using congrArg E.val h

end Q473Plus.Lie.Primes
