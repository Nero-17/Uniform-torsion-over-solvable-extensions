import Q473StrataSpecializePairNative33
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
variable {σ ι K β : Type*} [Field K] [LinearOrder β]
noncomputable section

def shiftedNative72 (g : ι → MvPolynomial σ K) (x : ι × (σ →₀ ℕ)) :=
  monomial x.2 1 * g x.1

theorem expandNative72 (p : MvPolynomial σ K) :
    ∑ t ∈ p.support, monomial t (p.coeff t) = p := by
  classical
  ext u
  by_cases hu : u ∈ p.support
  · simp [coeff_sum,coeff_monomial,hu]
  · have hz : p.coeff u = 0 := Classical.byContradiction fun hh => hu (mem_support_iff.mpr hh)
    simp [coeff_sum,coeff_monomial,hu,hz]

theorem shiftedSpanNative72 (g : ι → MvPolynomial σ K)
    (p : MvPolynomial σ K) (hp : p ∈ Ideal.span (Set.range g)) :
    p ∈ Submodule.span K (Set.range (shiftedNative72 g)) := by
  let W := Submodule.span K (Set.range (shiftedNative72 g))
  have aux : ∀ q : MvPolynomial σ K, q * p ∈ W := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      intro q
      have he : q * g i = ∑ a ∈ q.support, monomial a (q.coeff a) * g i := by
        rw [← Finset.sum_mul,expandNative72]
      rw [he]
      apply W.sum_mem
      intro a _
      have hm : monomial a (1 : K) * g i ∈ W := Submodule.subset_span ⟨(i,a),rfl⟩
      simpa only [← smul_mul_assoc,smul_monomial,smul_eq_mul,mul_one] using W.smul_mem (q.coeff a) hm
    | zero => intro q; rw [mul_zero]; exact W.zero_mem
    | add x y _ _ hx hy => intro q; rw [mul_add]; exact W.add_mem (hx q) (hy q)
    | smul a x _ hx =>
      intro q
      change q * (a*x) ∈ W
      rw [← mul_assoc]
      exact hx (q*a)
  simpa using aux 1

theorem shiftPairNative72 (g : ι → MvPolynomial σ K) (m : ι → σ →₀ ℕ)
    (i j : ι) (a b : σ →₀ ℕ) (he : a + m i = b + m j) :
    shiftedNative72 g (i,a) - shiftedNative72 g (j,b) =
      monomial (a + m i - (m i ⊔ m j)) 1 * pairNative33 (g i) (g j) (m i) (m j) := by
  classical
  have hs : m i ⊔ m j ≤ a + m i := sup_le (le_add_self)
    (by rw [he]; exact le_add_self)
  have hsub (t : σ →₀ ℕ) (ht : t ≤ m i ⊔ m j) :
      (a + m i - (m i ⊔ m j)) + ((m i ⊔ m j) - t) = (a + m i) - t := by
    ext k
    have h₁ := hs k
    have h₂ := ht k
    simp only [Finsupp.add_apply,Finsupp.tsub_apply] at h₁ h₂ ⊢
    omega
  simp only [shiftedNative72,pairNative33,mul_sub,← mul_assoc,monomial_mul,one_mul,
    hsub (m i) le_sup_left,hsub (m j) le_sup_right,add_tsub_cancel_right]
  rw [he,add_tsub_cancel_right]

#print axioms shiftPairNative72
end
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

