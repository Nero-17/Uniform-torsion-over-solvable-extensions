import Mathlib

namespace Q473Plus.Lie.Primes
open scoped TensorProduct

/-- Both embeddings are faithful since the quotient is a nonzero field.
The tensor product identifies the specified copies of the base field. -/
theorem commonOver06 (K A B : Type) [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B] :
    ∃ (L : Type) (_ : Field L) (f : A →+* L) (j : B →+* L),
      Function.Injective f ∧ Function.Injective j ∧
      ∀ a : K, j (algebraMap K B a) = f (algebraMap K A a) := by
  classical
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (A ⊗[K] B)
  letI : I.IsMaximal := hI
  letI : Field ((A ⊗[K] B) ⧸ I) := Ideal.Quotient.field I
  let l : A →ₐ[K] (A ⊗[K] B) := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[K] (A ⊗[K] B) := Algebra.TensorProduct.includeRight
  let q := Ideal.Quotient.mk I
  let f := q.comp l.toRingHom
  let j := q.comp r.toRingHom
  refine ⟨_, inferInstance, f, j, f.injective, j.injective, ?_⟩
  intro a
  change q (r (algebraMap K B a)) = q (l (algebraMap K A a))
  rw [r.commutes, l.commutes]

theorem commonComplexOver06 (F : Type) [Field F] [CharZero F] :
    ∃ (L : Type) (_ : Field L) (f : ℂ →+* L) (j : F →+* L),
      Function.Injective f ∧ Function.Injective j ∧
      ∀ a : ℚ, j (algebraMap ℚ F a) = f (algebraMap ℚ ℂ a) :=
  commonOver06 ℚ ℂ F

end Q473Plus.Lie.Primes
