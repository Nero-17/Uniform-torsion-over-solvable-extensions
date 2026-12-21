import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
variable {σ K β : Type*} [Field K] [LinearOrder β]

theorem shiftCoeffNative72 (g : MvPolynomial σ K) (a m : σ →₀ ℕ) :
    (monomial a 1 * g).coeff (a+m) = g.coeff m := by
  classical
  rw [coeff_mul,Finset.sum_eq_single (a,m)]
  · simp [coeff_monomial]
  · rintro ⟨i,j⟩ hij hne
    have he : i+j = a+m := Finset.mem_antidiagonal.mp hij
    have hi : i ≠ a := by
      intro e
      subst i
      exact hne (Prod.ext rfl (add_left_cancel he))
    simp [coeff_monomial,hi,Ne.symm hi]
  · simp [Finset.mem_antidiagonal]

theorem shiftZeroNative72 (w : (σ →₀ ℕ) → β)
    (shift : ∀ a b t, w a < w b → w (t+a) < w (t+b))
    (g : MvPolynomial σ K) (a m e : σ →₀ ℕ)
    (tail : ∀ t, g.coeff t ≠ 0 → t ≠ m → w t < w m)
    (he : w (a+m) < w e) :
    (monomial a 1 * g).coeff e = 0 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have eq : i+j = e := Finset.mem_antidiagonal.mp hij
  by_cases hi : i = a
  · subst i
    by_cases hj : g.coeff j = 0
    · simp [hj]
    exfalso
    rw [← eq] at he
    by_cases hm : j = m
    · subst j; exact lt_irrefl _ he
    · exact (shift _ _ a (tail j hj hm)).not_ge he.le
  · simp [coeff_monomial,hi,Ne.symm hi]

theorem productSupportNative72 (w : (σ →₀ ℕ) → β)
    (shift : ∀ a b t, w a < w b → w (t+a) < w (t+b))
    (inj : Function.Injective w)
    (q g : MvPolynomial σ K) (m b : σ →₀ ℕ)
    (lead : g.coeff m ≠ 0)
    (tail : ∀ t, g.coeff t ≠ 0 → t ≠ m → w t < w m)
    (hb : ∀ t, ¬ w t < w b → (q*g).coeff t = 0) :
    ∀ a ∈ q.support, w (a+m) < w b := by
  classical
  intro a ha
  obtain ⟨c,hc,htop⟩ := q.support.exists_max_image w ⟨a,ha⟩
  have hcm : (q*g).coeff (c+m) ≠ 0 := by
    rw [coeff_mul,Finset.sum_eq_single (c,m)]
    · exact mul_ne_zero (mem_support_iff.mp hc) lead
    · rintro ⟨u,v⟩ huv hne
      change q.coeff u * g.coeff v = 0
      by_cases hu : q.coeff u = 0
      · rw [hu,zero_mul]
      by_cases hv : g.coeff v = 0
      · rw [hv,mul_zero]
      have he : u+v = c+m := Finset.mem_antidiagonal.mp huv
      have h₁ := htop u (mem_support_iff.mpr hu)
      have h₂ : w (u+v) ≤ w (c+v) := by
        rw [add_comm u,add_comm c]
        rcases h₁.lt_or_eq with h | h
        · exact (shift _ _ v h).le
        · rw [inj h]
      exfalso
      by_cases h : v = m
      · subst v
        exact hne (Prod.ext (add_right_cancel he) rfl)
      · exact (h₂.trans_lt (shift _ _ c (tail v hv h))).ne (congrArg w he)
    · intro h
      exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  have hcb : w (c+m) < w b := Classical.byContradiction fun hn => hcm (hb _ hn)
  rcases (htop a ha).lt_or_eq with h | h
  · rw [add_comm a]
    exact (shift _ _ m h).trans (by rwa [add_comm m])
  · rwa [inj h]

#print axioms productSupportNative72
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
