import Q473Plus.Effect.JacobianQuotient

namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial

theorem jacobian_presentation {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {n : ℕ} {E : List (Formula K (Fin n))} (ok : ValidJacobianInput E)
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤) (rel : relations x E) :
    IsDomain R ∧ Algebra.Smooth K R := by
  have onto : Function.Surjective (aeval (R := K) x) := by
    rw [Algebra.adjoin_range_eq_range_aeval] at full
    intro y
    change y ∈ (aeval (R := K) x).range
    rw [full]
    trivial
  have ker : RingHom.ker (aeval (R := K) x) = equationIdeal E := rel
  have h := (validJacobianInput_iff_quotient E).mp ok
  rw [← ker] at h
  obtain ⟨dom, smooth⟩ := h
  let e := Ideal.quotientKerAlgEquivOfSurjective onto
  exact ⟨Function.Injective.isDomain e.symm e.symm.injective, Algebra.Smooth.of_equiv e⟩

end Q473Plus.Effect.Payload

