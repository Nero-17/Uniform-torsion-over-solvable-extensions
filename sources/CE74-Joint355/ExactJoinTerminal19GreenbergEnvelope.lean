import ExactJoinLie19EffectiveOutput

namespace Q473Plus.Lie
open Greenberg Grid.Model Q473.Main

theorem terminal19_greenberg_queries_max (d g P : ℕ) :
    d * ((2*g)^2 * ((2*g)^2).factorial) ≤
      d * max ((2*g)^2 * ((2*g)^2).factorial) (P^(2*(2*g)^2)) ∧
    ∀ p : ℕ, p ≤ P → d * p^(2*(2*g)^2) ≤
      d * max ((2*g)^2 * ((2*g)^2).factorial) (P^(2*(2*g)^2)) := by
  exact ⟨Nat.mul_le_mul_left d (le_max_left _ _), fun p hp =>
    Nat.mul_le_mul_left d ((Nat.pow_le_pow_left hp _).trans (le_max_right _ _))⟩

theorem terminal19_greenberg_prod_mono (g P P' : ℕ) (e e' : ℕ → ℕ)
    (hP : P ≤ P') (he : ∀ p : ℕ, p.Prime → p ≤ P → e p ≤ e' p) :
    torsionBound g P e ≤ torsionBound g P' e' := by
  unfold torsionBound
  have hs : (Finset.range (P + 1)).filter Nat.Prime ⊆
      (Finset.range (P' + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.add_le_add_right hP 1)), hprime⟩
  calc
    _ ≤ ∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, p ^ (2*g*e' p) := by
      apply Finset.prod_le_prod
      intro p hp
      obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
      exact Nat.pow_le_pow_right hprime.pos
        (Nat.mul_le_mul_left _ (he p hprime (Nat.le_of_lt_succ (Finset.mem_range.mp hr))))
    _ ≤ _ := by
      rw [← Finset.prod_sdiff hs (f := fun p => p ^ (2*g*e' p))]
      apply Nat.le_mul_of_pos_left
      apply Finset.prod_pos
      intro p hp
      exact pow_pos (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos _

theorem terminal19_greenberg_envelope (theory : ∀ r, Decomposition r) 
    (C C' : ℕ → ℕ → ℕ) (D D' g d : ℕ) (hD : D ≤ D')
    (first : C (2*g^2) (d*((2*g)^2 * ((2*g)^2).factorial)) ≤
      C' (2*g^2) (d*((2*g)^2 * ((2*g)^2).factorial)))
    (later : ∀ p : ℕ, p.Prime → p ≤ primeCutoff C D g d →
      C (2*g^2) (d*p^(2*(2*g)^2)) ≤ C' (2*g^2) (d*p^(2*(2*g)^2))) :
    primeCutoff C D g d ≤ primeCutoff C' D' g d ∧
    ∀ h, greenberg_layerBound theory C D g d h ≤ greenberg_layerBound theory C' D' g d h := by
  have cut : primeCutoff C D g d ≤ primeCutoff C' D' g d := by
    unfold primeCutoff
    exact max_le_max first (max_le_max hD le_rfl)
  refine ⟨cut, ?_⟩
  intro h
  unfold greenberg_layerBound
  apply terminal19_greenberg_prod_mono _ _ _ _ _ cut
  intro p hp hle
  unfold Grid.Model.greenbergPrimaryExponent primaryDepth
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    apply Nat.log_mono_right
    exact later p hp hle
  · apply Nat.log_mono_right
    exact hD

end Q473Plus.Lie

