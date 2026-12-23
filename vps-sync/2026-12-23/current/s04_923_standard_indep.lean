import Mathlib

open MvPolynomial
namespace Q473.Standard923
noncomputable section
variable {σ K : Type*} [Field K] (m : MonomialOrder σ) (J : Ideal (MvPolynomial σ K))

def initial : Ideal (MvPolynomial σ K) :=
  Ideal.span {p | ∃ f ∈ J, f ≠ 0 ∧ p = monomial (m.degree f) (1 : K)}

def standard := {d : σ →₀ ℕ | monomial d (1 : K) ∉ initial m J}

theorem independent :
    LinearIndependent K (fun d : standard m J =>
      Ideal.Quotient.mkₐ K J (monomial d.val (1 : K))) := by
  classical
  rw [linearIndependent_iff']
  intro s a h i hi
  let p : MvPolynomial σ K := ∑ j ∈ s, a j • monomial j.val (1 : K)
  have hp : p ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ K J p = 0
    simpa only [p, map_sum, map_smul] using h
  have hz : p = 0 := by
    by_contra hn
    have hd := mem_support_iff.mp (m.degree_mem_support hn)
    apply hd
    unfold p at *
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    have he : j.val ≠ m.degree (∑ k ∈ s, a k • monomial k.val (1 : K)) := by
      intro e
      apply j.property
      rw [e]
      exact Ideal.subset_span ⟨_, hp, hn, rfl⟩
    simp [coeff_smul, coeff_monomial, he]
  have hc : p.coeff i.val = 0 := by simp [hz]
  unfold p at hc
  rw [coeff_sum, Finset.sum_eq_single_of_mem i hi] at hc
  · simpa [coeff_smul, coeff_monomial] using hc
  · intro j _ hji
    have he : j.val ≠ i.val := fun e => hji (Subtype.ext e)
    simp [coeff_smul, coeff_monomial, he]

theorem finite_bound [Module.Finite K (MvPolynomial σ K ⧸ J)] :
    (standard m J).Finite ∧ (standard m J).ncard ≤ Module.finrank K (MvPolynomial σ K ⧸ J) := by
  have h := independent m J
  letI := h.finite
  letI := Fintype.ofFinite (standard m J)
  exact ⟨Set.toFinite _, by simpa only [Set.fintypeCard_eq_ncard] using h.fintype_card_le_finrank⟩
end
end Q473.Standard923
