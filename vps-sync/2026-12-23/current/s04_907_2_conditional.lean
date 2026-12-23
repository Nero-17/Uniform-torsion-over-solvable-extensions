import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

open NumberField Module

namespace CE74.S04.R907

/-- The power lattice is supplied by its full-rank basis. Its index is the
cardinality of the additive quotient, computed using the same basis. -/
theorem lattice_discr (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (N : Submodule ℤ (𝓞 K))
    (c : Basis ι ℤ N) [Finite ((𝓞 K) ⧸ N)] :
    Algebra.discr ℤ (N.subtype ∘ c) =
      (Nat.card ((𝓞 K) ⧸ N) : ℤ) ^ 2 * NumberField.discr K ∧
    Algebra.discr ℤ (N.subtype ∘ c) ≠ 0 ∧
    |NumberField.discr K| ≤ |Algebra.discr ℤ (N.subtype ∘ c)| := by
  have h := Algebra.discr_of_matrix_vecMul b (b.toMatrix (N.subtype ∘ c))
  rw [b.toMatrix_map_vecMul, NumberField.discr_eq_discr K b] at h
  have hi := Submodule.natAbs_det_basis_change b N c
  change (b.det (N.subtype ∘ c)).natAbs = _ at hi
  rw [Basis.det_apply] at hi
  have he : Algebra.discr ℤ (N.subtype ∘ c) =
      (Nat.card ((𝓞 K) ⧸ N) : ℤ) ^ 2 * NumberField.discr K := by
    rw [h, ← hi, Int.natCast_natAbs, sq_abs]
  have hp : 0 < (Nat.card ((𝓞 K) ⧸ N) : ℤ) := by
    exact_mod_cast (Nat.card_pos (α := ((𝓞 K) ⧸ N)))
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact mul_ne_zero (pow_ne_zero _ hp.ne') (NumberField.discr_ne_zero K)
  · rw [he, abs_mul, abs_of_nonneg (sq_nonneg (Nat.card ((𝓞 K) ⧸ N) : ℤ))]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by omega))

theorem power_discr (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 K)) (a : 𝓞 K)
    (N : Submodule ℤ (𝓞 K)) (c : Basis (Fin n) ℤ N)
    [Finite ((𝓞 K) ⧸ N)] (hc : ∀ i, (c i : 𝓞 K) = a ^ i.val)
    (D : ℤ) (hD : D = Algebra.discr ℤ (fun i : Fin n => a ^ i.val)) :
    D = (Nat.card ((𝓞 K) ⧸ N) : ℤ) ^ 2 * NumberField.discr K ∧
    D ≠ 0 ∧ |NumberField.discr K| ≤ |D| := by
  have hv : N.subtype ∘ c = fun i : Fin n => a ^ i.val := funext hc
  rw [hD, ← hv]
  exact lattice_discr K b N c

end CE74.S04.R907
