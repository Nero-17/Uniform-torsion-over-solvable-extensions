import Q473Plus.Effect.HilbertArithmetic
import Q473Plus.Effect.StdGotzmannTheta
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Payload Q473Plus.Effect.Atlas
theorem hilbert_functions (m t : ℕ) (ht : 0 < t)
    (χ : ℤ → ℤ) (a d g : ℕ)
    (rr : ∀ s : ℤ, 0 < s → 0 ≤ χ s ∧ (χ s)^2 = s^(2*(4*m)))
    (ambient : (a : ℤ) = χ (2*level m*t))
    (divisor : (a : ℤ) = χ (2*level m*t-1) + d)
    (graph : (g : ℤ)^2 = (graphPolarMatrix (2*level m*t)).det^(2*(4*m))) :
    a = hilbertX m t ∧ d = hilbertD m t ∧ g = hilbertG m t := by
  have hn : 0 < level m := (Nat.zero_le _).trans_lt (level_large m)
  have pos : 1 < 2*(level m : ℤ)*t := by
    have h : 0 < (level m : ℤ)*t := by positivity
    rw [mul_assoc]
    omega
  have val (s : ℤ) (h : 0 < s) : χ s = s^(4*m) := by
    obtain ⟨hp,he⟩ := rr s h
    rw [mul_comm 2 (4*m),pow_mul] at he
    exact (sq_eq_sq₀ hp (by positivity)).mp he
  rw [val _ (by omega)] at ambient
  rw [val _ (by omega)] at divisor
  have ha : a = (2*level m*t)^(4*m) := by exact_mod_cast ambient
  refine ⟨ha,?_,?_⟩
  · have sub : 1 ≤ 2*level m*t := by exact_mod_cast pos.le
    have eq : a = (2*level m*t-1)^(4*m) + d := by
      exact_mod_cast (show (a : ℤ) = ((↑(2*level m*t-1 : ℕ) : ℤ))^(4*m) + d by
        simpa only [Nat.cast_sub sub,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using divisor)
    unfold hilbertD
    omega
  · have he := graph_euler (by positivity : 0 ≤ (g : ℤ)) graph
    rw [show 2*(4*m) = 8*m by omega] at he
    unfold hilbertG
    exact_mod_cast he
end Q473Plus.Effect.RankTables.StandardChart
