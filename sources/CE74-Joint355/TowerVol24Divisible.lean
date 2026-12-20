import TowerVol24Big
open Filter Module
namespace Q473Plus.Cad

theorem tower_vol24_multiple_rank {K : Type} [Field K] [Algebra ℂ K]
    (V : ℕ → Submodule ℂ K) [∀ n, FiniteDimensional ℂ (V n)]
    (prod : ∀ i j, ∀ x ∈ V i, ∀ y ∈ V j, x * y ∈ V (i+j))
    (n q : ℕ) (hq : 0 < q) :
    finrank ℂ (V n) ≤ finrank ℂ (V (q*n)) := by
  by_cases zero : finrank ℂ (V n) = 0
  · rw [zero]
    exact Nat.zero_le _
  have : Nontrivial (V n) := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨s, hs⟩ := exists_ne (0 : V n)
  have hn : (s : K) ≠ 0 := fun h => hs (Subtype.ext h)
  induction q, hq using Nat.le_induction with
  | base =>
    exact le_of_eq (congrArg (fun j : ℕ => finrank ℂ (V j)) (Nat.one_mul n).symm)
  | succ q hq ih =>
    rw [Nat.succ_mul]
    let f : V (q*n) →ₗ[ℂ] V (q*n+n) :=
      { toFun := fun x => ⟨(x : K) * s, prod _ _ _ x.property _ s.property⟩
        map_add' := fun x y => Subtype.ext (add_mul (x : K) (y : K) (s : K))
        map_smul' := fun c x => Subtype.ext (smul_mul_assoc c (x : K) (s : K)) }
    have inj : Function.Injective f := by
      intro x y h
      exact Subtype.ext (mul_right_cancel₀ hn (congrArg Subtype.val h))
    exact ih.trans (LinearMap.finrank_le_finrank_of_injective inj)

theorem tower_vol24_divisible {K : Type} [Field K] [Algebra ℂ K]
    (V : ℕ → Submodule ℂ K) [∀ n, FiniteDimensional ℂ (V n)]
    (prod : ∀ i j, ∀ x ∈ V i, ∀ y ∈ V j, x * y ∈ V (i+j))
    (r q : ℕ) (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    (big : ∃ᶠ k : ℕ in atTop, c ≤ ((r+1).factorial : ℝ) /
      ((k+1 : ℕ) : ℝ)^(r+1) * finrank ℂ (V (k+1))) :
    0 < c / (q : ℝ)^(r+1) ∧
    ∃ᶠ k : ℕ in atTop, c / (q : ℝ)^(r+1) ≤ ((r+1).factorial : ℝ) /
      ((q*(k+1) : ℕ) : ℝ)^(r+1) * finrank ℂ (V (q*(k+1))) := by
  refine ⟨by positivity, big.mp ?_⟩
  filter_upwards with k hk
  have rank : (finrank ℂ (V (k+1)) : ℝ) ≤ finrank ℂ (V (q*(k+1))) := by
    exact_mod_cast tower_vol24_multiple_rank V prod (k+1) q hq
  refine (div_le_div_of_nonneg_right hk (by positivity : 0 ≤ (q : ℝ)^(r+1))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left rank
    (show 0 ≤ ((r+1).factorial : ℝ) / ((q*(k+1) : ℕ) : ℝ)^(r+1) by positivity))
  rw [Nat.cast_mul, mul_pow]
  exact le_of_eq (by ring)

#print axioms tower_vol24_divisible
end Q473Plus.Cad
