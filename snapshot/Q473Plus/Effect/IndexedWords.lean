import Q473Plus.Effect.ComputedExceptional
namespace Q473Plus.Effect
open MvPolynomial
variable {K : Type} [Field K] [DecidableEq K] {a : ℕ} {N : Type} [Fintype N] [DecidableEq N]

def indexedExponent (w : Fin a → N) : N →₀ ℕ :=
  let f := fun j => ∑ i, if w i = j then 1 else 0
  ⟨Finset.univ.filter fun j => f j ≠ 0, f, fun j => by simp⟩

theorem indexed_exponent_eq (w : Fin a → N) :
    indexedExponent w = ∑ i, Finsupp.single (w i) 1 := by
  ext j
  simp [indexedExponent,Finsupp.single_apply]

def indexedArray (u : (Fin a → N) → K) : MvPolynomial (N) K :=
  let f := fun s => ∑ w, if indexedExponent w = s then u w else 0
  let powers := Finset.univ.image (indexedExponent (a := a) (N := N))
  AddMonoidAlgebra.ofCoeff ⟨powers.filter fun s => f s ≠ 0, f, fun s => by
    rw [Finset.mem_filter]
    refine and_iff_right_of_imp fun h => ?_
    by_contra bad
    apply h
    exact Finset.sum_eq_zero fun w hw => ite_eq_right fun e =>
      bad (Finset.mem_image.mpr ⟨w,hw,e⟩)⟩

theorem indexedArray_eq (u : (Fin a → N) → K) : indexedArray u = wordForm u := by
  ext s
  unfold wordForm
  rw [coeff_sum]
  change (∑ w, if indexedExponent w = s then u w else 0) = _
  apply Finset.sum_congr rfl
  intro w _
  rw [indexed_exponent_eq,← coeff_monomial,monomial_sum_index]
  rfl
end Q473Plus.Effect
