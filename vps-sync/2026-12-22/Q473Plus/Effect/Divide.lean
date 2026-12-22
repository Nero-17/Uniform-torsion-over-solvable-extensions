import Q473Plus.Effect.SeedBound
open Polynomial
namespace Q473Plus.Dominance

def convDegree {K : Type*} [Semiring K] (p : K[X]) : ℕ :=
  p.coeff.support.sup id

theorem convDegree_eq {K : Type*} [Semiring K] (p : K[X]) :
    convDegree p = p.natDegree := by
  apply le_antisymm
  · exact Finset.sup_le fun i hi => le_natDegree_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_contra hn
    exact hi.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hn))

variable {K : Type*} [Field K] [DecidableEq K]

def checkSeedQuotient (p q : K[X]) (P : ℤ[X]) : Bool :=
  decide (∀ i : Fin (convDegree p + convDegree q + convDegree P + 1),
    (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i.val, p.coeff x.1 * q.coeff x.2) =
      (P.coeff i.val : K))

theorem checkSeedQuotient_iff (p q : K[X]) (P : ℤ[X]) :
    checkSeedQuotient p q P = true ↔ p * q = P.map (algebraMap ℤ K) := by
  unfold checkSeedQuotient
  rw [decide_eq_true_eq]
  constructor
  · intro h
    ext i
    by_cases hi : i < convDegree p + convDegree q + convDegree P + 1
    · rw [coeff_mul, coeff_map]
      exact h ⟨i, hi⟩
    · simp only [convDegree_eq] at hi
      have hp : (p * q).natDegree ≤ p.natDegree + q.natDegree := Polynomial.natDegree_mul_le
      have hP : (P.map (algebraMap ℤ K)).natDegree ≤ P.natDegree := natDegree_map_le
      rw [coeff_eq_zero_of_natDegree_lt (show (p * q).natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show (P.map (algebraMap ℤ K)).natDegree < i by omega)]
  · intro h i
    rw [← coeff_mul, h, coeff_map]
    rfl

theorem seed_dvd_iff_check (p : K[X]) (P : ℤ[X]) :
    p ∣ P.map (algebraMap ℤ K) ↔ ∃ q, checkSeedQuotient p q P = true := by
  simp only [dvd_def, checkSeedQuotient_iff]
  exact exists_congr fun _ => eq_comm
#print axioms seed_dvd_iff_check

end Q473Plus.Dominance
