import Mathlib

open Matrix

namespace Q473Plus.Lie.Nearby.BlockUnits

variable {n : ℕ} {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
  {d : Fin n → ℕ}

abbrev Blocks (F : Type*) (d : Fin n → ℕ) :=
  ∀ i, Matrix (Fin (d i)) (Fin (d i)) F

def U (F : Type*) [Field F] (d : Fin n → ℕ) (i : Fin n) (a b : Fin (d i)) :
    Blocks F d := Pi.single i (Matrix.single a b 1)

theorem units_mul (i : Fin n) (a b c : Fin (d i)) :
    U F d i a b * U F d i b c = U F d i a c := by
  funext k
  by_cases h : k = i
  · subst k
    simp [U]
  · simp [U, Pi.single_eq_of_ne h]

theorem units_off (i j : Fin n) (h : i ≠ j) (a b : Fin (d i)) (c e : Fin (d j)) :
    U F d i a b * U F d j c e = 0 := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [U, Pi.single_eq_of_ne h]
  · simp [U, Pi.single_eq_of_ne hk]

theorem units_cross (i : Fin n) (a b c e : Fin (d i)) (h : b ≠ c) :
    U F d i a b * U F d i c e = 0 := by
  funext k
  by_cases hk : k = i
  · subst k
    simp only [U, Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply]
    exact Matrix.single_mul_single_of_ne _ _ _ _ h _
  · simp [U, Pi.single_eq_of_ne hk]

theorem units_diag : (∑ i, ∑ a, U F d i a a) = 1 := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp [U, Finset.sum_apply, Matrix.sum_single_one]
  · intro j _ hj
    simp [U, Finset.sum_apply, Pi.single_eq_of_ne hj.symm]
  · simp

theorem units_act (X : Blocks F d) (i : Fin n) (b z : Fin (d i)) :
    X * U F d i b z = ∑ a, X i a b • U F d i a z := by
  funext k
  by_cases hk : k = i
  · subst k
    simp only [Pi.mul_apply, U, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply]
    ext r s
    rw [Matrix.sum_apply, Finset.sum_eq_single r]
    · by_cases hs : s = z
      · subst s
        simp
      · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hs]
        simp [Matrix.single, Ne.symm hs]
    · intro a _ ha
      simp [Matrix.single, ha]
    · simp
  · simp [U, Finset.sum_apply, Pi.single_eq_of_ne hk]

variable (ρ : Blocks F d →ₐ[F] Matrix I I F)

noncomputable def D (i : Fin n) (a : Fin (d i)) := ρ (U F d i a a)

noncomputable def E (i : Fin n) (a b : Fin (d i)) : Module.End F (I → F) :=
  Matrix.toLinAlgEquiv' (ρ (U F d i a b))

theorem block_units (hρ : Function.Injective ρ) :
    (∀ i a b c, E ρ i a b * E ρ i b c = E ρ i a c) ∧
    (∀ i j, i ≠ j → ∀ a b c e, E ρ i a b * E ρ j c e = 0) ∧
    (∀ i a b c e, b ≠ c → E ρ i a b * E ρ i c e = 0) ∧
    (∑ i, ∑ a, E ρ i a a) = 1 ∧
    (∀ i a, D ρ i a ∈ Set.range ρ) ∧
    (∀ i a, D ρ i a ≠ 0) ∧
    (∀ i a x, D ρ i a *ᵥ x = E ρ i a a x) ∧
    ∀ (X : Blocks F d) i b z (v : I → F),
      ρ X *ᵥ (E ρ i b z v) = ∑ a, X i a b • E ρ i a z v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a b c
    unfold E
    rw [← map_mul, ← map_mul, units_mul]
  · intro i j h a b c e
    unfold E
    rw [← map_mul, ← map_mul, units_off i j h, map_zero, map_zero]
  · intro i a b c e h
    unfold E
    rw [← map_mul, ← map_mul, units_cross i a b c e h, map_zero, map_zero]
  · have h := congrArg (fun x => Matrix.toLinAlgEquiv' (ρ x)) (units_diag (F := F) (d := d))
    simpa only [E, map_sum, map_one] using h
  · exact fun i a => ⟨U F d i a a, rfl⟩
  · intro i a h
    have he : U F d i a a = 0 := hρ (h.trans (map_zero ρ).symm)
    have he' := congrArg (fun x : Blocks F d => x i a a) he
    simpa [U] using he'
  · exact fun _ _ _ => rfl
  · intro X i b z v
    simp only [E, Matrix.toLinAlgEquiv'_apply]
    rw [Matrix.mulVec_mulVec, ← map_mul, units_act, map_sum, Matrix.sum_mulVec]
    simp only [map_smul, Matrix.smul_mulVec]

end Q473Plus.Lie.Nearby.BlockUnits
