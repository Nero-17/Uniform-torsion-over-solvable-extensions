import Q473Plus.Effect.ErasedJacobian
import Q473Plus.Effect.NonemptyTest

namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem validJacobianInput_iff_quotient (E : List (Formula K (Fin n))) :
    ValidJacobianInput E ↔ IsDomain (MvPolynomial (Fin n) K ⧸ equationIdeal E) ∧
      Algebra.Smooth K (MvPolynomial (Fin n) K ⧸ equationIdeal E) := by
  constructor
  · rintro ⟨S,ring,alg,dom,smooth,x,full,rel⟩
    have onto : Function.Surjective (aeval (R := K) x) := by
      rw [Algebra.adjoin_range_eq_range_aeval] at full
      intro y
      change y ∈ (aeval (R := K) x).range
      rw [full]
      trivial
    have ker : RingHom.ker (aeval (R := K) x).toRingHom = equationIdeal E := rel
    rw [← ker]
    let e := Ideal.quotientKerAlgEquivOfSurjective onto
    exact ⟨Function.Injective.isDomain e e.injective, Algebra.Smooth.of_equiv e.symm⟩
  · rintro ⟨dom,smooth⟩
    let q := Ideal.Quotient.mkₐ K (equationIdeal E)
    let x := fun i => q (X i)
    have eq : aeval (R := K) x = q := by
      ext i : 1
      exact aeval_X x i
    refine validJacobianInput x ?_ E ?_
    · rw [Algebra.adjoin_range_eq_range_aeval, eq]
      apply top_unique
      intro y _
      exact Ideal.Quotient.mk_surjective y
    · unfold relations
      rw [eq]
      exact Ideal.mk_ker

end Q473Plus.Effect.Payload
