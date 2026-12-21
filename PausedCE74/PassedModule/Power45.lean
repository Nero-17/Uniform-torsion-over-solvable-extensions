import Power30
open MvPolynomial
namespace Cartier473
variable {σ k B : Type*} [CommRing k] [DecidableEq σ] [CommRing B]

theorem power45_quotient_lift (i : σ)
    (q : MvPolynomial {j : σ // j ≠ i} k →+* B) (hq : Function.Surjective q)
    (H : Ideal B) (z : B ⧸ H) :
    ∃ a : MvPolynomial σ k, ∃ n : ℕ,
      a.IsHomogeneous n ∧ Ideal.Quotient.mk H (q (dehom11 k i a)) = z :=
  power30_lift i q (Ideal.Quotient.mk H) hq Ideal.Quotient.mk_surjective z

theorem power45_quotient_finite (i : σ)
    (q : MvPolynomial {j : σ // j ≠ i} k →+* B) (hq : Function.Surjective q)
    (H : Ideal B) {ι : Type*} [Fintype ι] (z : ι → B ⧸ H) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ a : ι, ∃ F : MvPolynomial σ k,
      F.IsHomogeneous d ∧ Ideal.Quotient.mk H (q (dehom11 k i F)) = z a :=
  dehom24_chart_finite i ((Ideal.Quotient.mk H).comp q)
    ((show Function.Surjective (Ideal.Quotient.mk H) from
      Ideal.Quotient.mk_surjective).comp hq) z

end Cartier473
