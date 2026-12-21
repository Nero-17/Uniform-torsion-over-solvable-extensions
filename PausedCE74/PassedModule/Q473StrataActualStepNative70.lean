import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem actualStepNative70 {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K))
    (g : MvPolynomial σ K) (hg : g ∈ I) (m e : σ →₀ ℕ)
    (h : m ≤ e) (hc : g.coeff m ≠ 0) (T : Set (σ →₀ ℕ))
    (tail : ∀ t, g.coeff t ≠ 0 → t ≠ m → e - m + t ∈ T) :
    Ideal.Quotient.mk I (monomial e 1) ∈
      Submodule.span K {a | ∃ t ∈ T, Ideal.Quotient.mk I (monomial t 1) = a} := by
  classical
  let q := Ideal.Quotient.mkₐ K I
  let S := Submodule.span K {a | ∃ t ∈ T, Ideal.Quotient.mk I (monomial t 1) = a}
  let p := monomial m (g.coeff m) - g
  have expand : ∑ t ∈ p.support, monomial t (p.coeff t) = p := by
    ext u
    by_cases hu : u ∈ p.support
    · simp [coeff_sum,coeff_monomial,hu]
    · have hz : p.coeff u = 0 := by
        by_contra hh
        exact hu (mem_support_iff.mpr hh)
      simp [coeff_sum,coeff_monomial,hu,hz]
  have mem : q (monomial (e-m) 1 * p) ∈ S := by

    have eq : q (monomial (e-m) 1 * p) =
        ∑ t ∈ p.support, q (monomial (e-m) 1 * monomial t (p.coeff t)) := by
      rw [← map_sum,← Finset.mul_sum,expand]
    rw [eq]
    apply S.sum_mem
    intro t ht
    have hn := mem_support_iff.mp ht
    have ne : t ≠ m := by
      intro he
      subst t
      exact hn (by simp [p,coeff_monomial])
    have hg' : g.coeff t ≠ 0 := fun hz => hn (by simp [p,coeff_monomial,ne,Ne.symm ne,hz])
    have base : q (monomial (e-m+t) 1) ∈ S :=
      Submodule.subset_span ⟨e-m+t,tail t hg' ne,rfl⟩
    rw [monomial_mul,one_mul]
    simpa only [← map_smul,smul_monomial,smul_eq_mul,mul_one] using S.smul_mem (p.coeff t) base
  have hzero : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
  have eq : q (monomial (e-m) 1 * p) = g.coeff m • q (monomial e 1) := by
    unfold p
    rw [mul_sub,map_sub,map_mul q _ g,hzero,mul_zero,sub_zero,monomial_mul,
      tsub_add_cancel_of_le h,one_mul,← map_smul,smul_monomial,smul_eq_mul,mul_one]
  rw [eq] at mem
  have hm := S.smul_mem (g.coeff m)⁻¹ mem
  rw [inv_smul_smul₀ hc] at hm
  exact hm

#print axioms actualStepNative70
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

