import Mathlib

namespace Q473.Strata968
open MvPolynomial
variable {K : Type*} [Field K] {n : ℕ} {q g : MvPolynomial (Fin n) K}

theorem principalNonempty_iff (hq : Irreducible q) :
    (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Ideal.span {q}) g) :
      Set (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ Ideal.span {q}))).Nonempty ↔ ¬ q ∣ g := by
  letI : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
  letI : IsDomain (MvPolynomial (Fin n) K ⧸ Ideal.span {q}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr inferInstance
  have hz : Ideal.Quotient.mk (Ideal.span {q}) g = 0 ↔ q ∣ g := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨P, hP⟩ hd
    change Ideal.Quotient.mk (Ideal.span {q}) g ∉ P.asIdeal at hP
    exact hP ((hz.mpr hd).symm ▸ P.asIdeal.zero_mem)
  · intro hd
    refine ⟨⟨⊥, inferInstance⟩, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {q}) g ∉ (⊥ : Ideal _)
    rw [Ideal.mem_bot, hz]
    exact hd

theorem principalNonempty_of_totalDegree_lt (hq : Irreducible q) (hg : g ≠ 0)
    (hlt : g.totalDegree < q.totalDegree) :
    (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Ideal.span {q}) g) :
      Set (PrimeSpectrum (MvPolynomial (Fin n) K ⧸ Ideal.span {q}))).Nonempty := by
  apply (principalNonempty_iff hq).mpr
  rintro ⟨a, ha⟩
  have h : a ≠ 0 := fun e => hg (by rw [ha, e, mul_zero])
  rw [ha, totalDegree_mul_of_isDomain hq.ne_zero h] at hlt
  omega

#print axioms principalNonempty_iff
#print axioms principalNonempty_of_totalDegree_lt
end Q473.Strata968
