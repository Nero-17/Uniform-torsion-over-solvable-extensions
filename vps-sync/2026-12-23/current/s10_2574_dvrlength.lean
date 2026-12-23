import Mathlib

namespace Q473.DVRLength2574

open IsLocalRing

theorem dvr_length {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (π : R)
    (hπ : Ideal.span {π} = maximalIdeal R) (u : Rˣ) (e : ℕ) :
    let A := R ⧸ Ideal.span {(u : R) * π ^ e}
    Module.length A A = (e : ℕ∞) := by
  have hI : Ideal.span {(u : R) * π ^ e} = maximalIdeal R ^ e := by
    rw [← hπ, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
    exact Associated.symm ⟨u, mul_comm _ _⟩
  dsimp only
  rw [hI]
  rw [← Module.length_eq_of_surjective (S := R)
    (R := R ⧸ maximalIdeal R ^ e) Ideal.Quotient.mk_surjective]
  rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

end Q473.DVRLength2574
