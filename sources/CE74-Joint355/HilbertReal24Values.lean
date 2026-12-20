import HilbertDegree
import HilbertGotzSamples

namespace Q473Plus.Effect.Payload
open Atlas RankTables RankTables.StandardChart

theorem hilbert_real24_values (V : Type) [AddCommGroup V] (m t : ℕ) (ht : 0 < t)
    (torsion : ∀ s : ℤ, 0 < s → (Nat.card (HilbertTorsion V s) : ℤ) = s^(2*(4*m)))
    (ambient graph twist divisor : ℤ) (ha : 0 ≤ ambient) (hg : 0 ≤ graph)
    (hw : 0 ≤ twist)
    (rrA : ambient^2 = (Nat.card (HilbertTorsion V (2*(level m : ℤ)*t)) : ℤ))
    (rrG : graph^2 = (Nat.card (HilbertGraphKernel V (2*(level m : ℤ)*t)) : ℤ))
    (rrW : twist^2 = (Nat.card (HilbertTorsion V (2*(level m : ℤ)*t-1)) : ℤ))
    (seq : twist + divisor = ambient) :
    ambient = (hilbertX m t : ℤ) ∧
    divisor = (hilbertX m t : ℤ) - (2*(level m : ℤ)*t-1)^(4*m) ∧
    graph = (hilbertG m t : ℤ) := by
  obtain ⟨hx, hy⟩ := hilbert_same_power_values V m t ht torsion ambient graph ha hg rrA rrG
  have hn : 0 < level m := Nat.zero_lt_of_lt (level_large m)
  have hprod : 0 < (level m : ℤ)*t := by positivity
  have hpos : 0 < 2*(level m : ℤ)*t-1 := by
    rw [mul_assoc]
    omega
  rw [torsion _ hpos,mul_comm 2 (4*m),pow_mul] at rrW
  have he : twist = (2*(level m : ℤ)*t-1)^(4*m) :=
    (sq_eq_sq₀ hw (by positivity)).mp rrW
  refine ⟨hx, ?_, hy⟩
  rw [← hx, ← he, ← seq]
  abel

#print axioms hilbert_real24_values
end Q473Plus.Effect.Payload
