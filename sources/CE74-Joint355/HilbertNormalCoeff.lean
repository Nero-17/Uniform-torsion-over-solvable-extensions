import HilbertBoundedCode

namespace Q473Plus.Effect.Payload.HilbertBoundedCode
open scoped BigOperators

/-- The normal monomials on the common cone separate all coefficients in a
reduced relation, including the case where this cone is a labelled graph. -/
theorem coefficient_unique {L X J : Type} [Field L] [Fintype J]
    (cone : Set X) (normal : J → X → L) (pivot : X → L)
    (indep : LinearIndependent L (fun i => fun x : cone => normal i x.val))
    (a b : J → L)
    (ha : ∀ x ∈ cone, pivot x = ∑ i, a i * normal i x)
    (hb : ∀ x ∈ cone, pivot x = ∑ i, b i * normal i x) :
    a = b := by
  classical
  have h : ∑ i, (a i - b i) • (fun x : cone => normal i x.val) = 0 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      ← ha x.val x.property, ← hb x.val x.property, sub_self, Pi.zero_apply]
  have hz := Fintype.linearIndependent_iff.mp indep (fun i => a i - b i) h
  exact funext fun i => sub_eq_zero.mp (hz i)

#print axioms coefficient_unique
end Q473Plus.Effect.Payload.HilbertBoundedCode
