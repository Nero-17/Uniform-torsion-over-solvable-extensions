import TowerHilbertRestriction
open Module Filter
namespace Q473Plus.Cad
theorem tower_hilbert_difference (P Q : Polynomial ℝ) (r : ℕ)
    (hp : P.natDegree ≤ r + 1) (hq : Q.natDegree ≤ r + 1)
    (hc : P.coeff (r + 1) = Q.coeff (r + 1)) :
    (P - Q).natDegree ≤ r := by
  have hd : (P - Q).natDegree ≤ r + 1 :=
    (Polynomial.natDegree_sub_le P Q).trans (max_le hp hq)
  by_contra h
  have he : (P - Q).natDegree = r + 1 := by omega
  have hn : P - Q ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at he
    omega
  have hz : (P - Q).coeff (P - Q).natDegree = 0 := by
    rw [he, Polynomial.coeff_sub, hc, sub_self]
  rw [Polynomial.coeff_natDegree] at hz
  exact Polynomial.leadingCoeff_ne_zero.mpr hn hz

theorem tower_finrank_exact {X Y U : Type}
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (i : X →ₗ[ℂ] Y) (p : Y →ₗ[ℂ] U)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (he : LinearMap.range i = LinearMap.ker p) :
    (finrank ℂ U : ℝ) = (finrank ℂ Y : ℝ) - (finrank ℂ X : ℝ) := by
  have h := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top, ← he,
    LinearMap.finrank_range_of_inj hi] at h
  apply eq_sub_of_add_eq
  exact_mod_cast h

theorem tower_restriction_polynomial (m : ℕ → ℕ)
    (X Y U : ℕ → Type)
    [∀ k, AddCommGroup (X k)] [∀ k, Module ℂ (X k)] [∀ k, FiniteDimensional ℂ (X k)]
    [∀ k, AddCommGroup (Y k)] [∀ k, Module ℂ (Y k)] [∀ k, FiniteDimensional ℂ (Y k)]
    [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, FiniteDimensional ℂ (U k)]
    (seq : ∀ᶠ k in atTop, ∃ i : X k →ₗ[ℂ] Y k, ∃ p : Y k →ₗ[ℂ] U k,
      Function.Injective i ∧ Function.Surjective p ∧ LinearMap.range i = LinearMap.ker p)
    (P Q : Polynomial ℝ) (r : ℕ)
    (hp : P.natDegree ≤ r + 1) (hq : Q.natDegree ≤ r + 1)
    (hc : P.coeff (r + 1) = Q.coeff (r + 1))
    (hy : ∀ᶠ k in atTop, (finrank ℂ (Y k) : ℝ) = P.eval (m k : ℝ))
    (hx : ∀ᶠ k in atTop, (finrank ℂ (X k) : ℝ) = Q.eval (m k : ℝ)) :
    (P-Q).natDegree ≤ r ∧ ∀ᶠ k in atTop,
      (finrank ℂ (U k) : ℝ) = (P-Q).eval (m k : ℝ) := by
  refine ⟨tower_hilbert_difference P Q r hp hq hc, ?_⟩
  filter_upwards [seq, hy, hx] with k hk hyk hxk
  obtain ⟨i,p,hi,hp',he⟩ := hk
  rw [tower_finrank_exact i p hi hp' he, hyk, hxk, Polynomial.eval_sub]
end Q473Plus.Cad
