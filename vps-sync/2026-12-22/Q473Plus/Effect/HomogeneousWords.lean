import Q473Plus.Effect.WordDivisor
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r n : ℕ}
theorem monomial_word (s : Fin r →₀ ℕ) (hs : s.degree = n) :
    ∃ w : Fin n → Fin r, (∏ i, X (w i) : MvPolynomial (Fin r) Ω) = monomial s 1 := by
  classical
  have card : Fintype.card (Σ i, Fin (s i)) = n := by
    simpa only [Fintype.card_sigma,Fintype.card_fin,Finsupp.degree_eq_sum] using hs
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun i => (e i).1, ?_⟩
  rw [e.prod_comp (fun j => (X j.1 : MvPolynomial (Fin r) Ω)),
    Fintype.prod_sigma,monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
  simp

theorem homogeneous_words (P : MvPolynomial (Fin r) Ω) (h : P.IsHomogeneous n) :
    ∃ v : (Fin n → Fin r) → Ω, P = ∑ w, C (v w) * ∏ i, X (w i) := by
  classical
  choose w hw using fun s : ↥P.support =>
    monomial_word (Ω := Ω) s.val (n := n) (by rw [Finsupp.degree_eq_weight_one]; exact h (mem_support_iff.mp s.property))
  refine ⟨fun z => ∑ s : ↥P.support, if w s = z then P.coeff s.val else 0,?_⟩
  simp only [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine P.as_sum.trans ?_
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro s _
  simp only [apply_ite C, map_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,hw]
  simp [monomial_eq]
end Q473Plus.Effect.Atlas.Query
