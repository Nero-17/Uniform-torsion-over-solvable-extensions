import Mathlib

namespace Q473.Entries2091
open Polynomial
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {I J M N R S : Type*}

abbrev Index (I J M N R S : Type*) :=
  Option ((I × J) ⊕ ((M × N) ⊕ (R × S)))

def entries (u : Matrix I J L) (P : Matrix M N L) (Q : Matrix R S L)
    (z : L) : Index I J M N R S → L
  | none => z⁻¹
  | some (.inl a) => u a.1 a.2
  | some (.inr (.inl a)) => P a.1 a.2
  | some (.inr (.inr a)) => Q a.1 a.2

theorem represent (F : IntermediateField K L) (b : PowerBasis K F)
    (x : F) : ∃ p : K[X], aeval (b.gen : L) p = (x : L) := by
  let p : K[X] := ∑ j : Fin b.dim, C (b.basis.repr x j) * X ^ j.val
  have hp : aeval b.gen p = x := by
    simpa only [p, map_sum, map_mul, aeval_C, map_pow, aeval_X,
      b.basis_eq_pow, Algebra.smul_def] using b.basis.sum_repr x
  refine ⟨p, ?_⟩
  change aeval (F.val b.gen) p = F.val x
  rw [aeval_algHom_apply, hp]

theorem matrix_entries [Finite I] [Finite J] [Finite M] [Finite N] [Finite R] [Finite S]
    (u : Matrix I J L) (P : Matrix M N L) (Q : Matrix R S L) (z : L) (hz : z ≠ 0)
    (b : PowerBasis K (IntermediateField.adjoin K (Set.range (entries u P Q z)))) :
    (Set.range (entries u P Q z)).Finite ∧
    ∃ p : Index I J M N R S → K[X],
      (∀ a, aeval (b.gen : L) (p a) = entries u P Q z a) ∧
      (∀ i j, aeval (b.gen : L) (p (some (.inl (i,j)))) = u i j) ∧
      (∀ i j, aeval (b.gen : L) (p (some (.inr (.inl (i,j))))) = P i j) ∧
      (∀ i j, aeval (b.gen : L) (p (some (.inr (.inr (i,j))))) = Q i j) ∧
      aeval (b.gen : L) (p none) * z = 1 := by
  let F := IntermediateField.adjoin K (Set.range (entries u P Q z))
  let x : Index I J M N R S → F := fun a =>
    ⟨entries u P Q z a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩
  choose p hp using fun a => represent F b (x a)
  refine ⟨Set.finite_range _, p, hp, fun i j => hp (some (.inl (i,j))),
    fun i j => hp (some (.inr (.inl (i,j)))), fun i j => hp (some (.inr (.inr (i,j)))), ?_⟩
  rw [hp none]
  exact inv_mul_cancel₀ hz

end
end Q473.Entries2091
