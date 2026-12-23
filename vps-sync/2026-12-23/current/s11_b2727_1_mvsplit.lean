import Mathlib

noncomputable section
namespace Q473.MvSplit2727
open MvPolynomial

variable {I G K : Type*} [Field K]

def specialize : MvPolynomial (Option I) K →+* Polynomial (MvPolynomial I K) :=
  eval₂Hom (Polynomial.C.comp (C : K →+* MvPolynomial I K)) (fun
    | none => Polynomial.X
    | some i => -Polynomial.C (X i : MvPolynomial I K))

@[simp] theorem specialize_none :
    specialize (X none : MvPolynomial (Option I) K) = Polynomial.X := by
  rw [specialize, eval₂Hom_X']

@[simp] theorem specialize_some (i : I) :
    specialize (X (some i) : MvPolynomial (Option I) K) = -Polynomial.C (X i : MvPolynomial I K) := by
  rw [specialize, eval₂Hom_X']

@[simp] theorem specialize_const (x : K) :
    specialize (C x : MvPolynomial (Option I) K) = Polynomial.C (C x) := by
  rw [specialize, eval₂Hom_C, RingHom.comp_apply]

variable [Fintype I] [Fintype G]

def product (z : G → I → K) : MvPolynomial (Option I) K :=
  ∏ g : G, (X none + ∑ i : I, C (z g i) * X (some i))

theorem specialize_product (z : G → I → K) :
    specialize (product z) =
      ∏ g : G, (Polynomial.X - Polynomial.C (∑ i : I, C (z g i) * X i)) := by
  unfold product
  rw [map_prod]
  refine Finset.prod_congr rfl fun g _ => ?_
  simp only [map_add, map_sum, map_mul, specialize_none, specialize_const,
    specialize_some, sub_eq_add_neg]
  apply congrArg (Polynomial.X + ·)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem split_of_coeff_eq (z w : G → I → K)
    (h : ∀ d : Option I →₀ ℕ, (product z).coeff d = (product w).coeff d) :
    (∏ g : G, (Polynomial.X - Polynomial.C (∑ i : I, C (z g i) * X i))) =
      ∏ g : G, (Polynomial.X - Polynomial.C (∑ i : I, C (w g i) * X i)) := by
  have hp : product z = product w := MvPolynomial.ext (product z) (product w) h
  rw [← specialize_product z, ← specialize_product w, hp]

end Q473.MvSplit2727

#print axioms Q473.MvSplit2727.split_of_coeff_eq
