import HilbertReal24Segre
import Mathlib.Algebra.Polynomial.Roots

namespace Q473Plus.Effect.Payload
open Atlas RankTables RankTables.StandardChart Polynomial

/-- Riemann–Roch on a tail of the powers determines the graph polynomial,
including the twists outside that tail. -/
theorem hilbert_universal_segre_polynomial (V : Type) [AddCommGroup V]
    (m cutoff : ℕ) (P : Polynomial ℤ)
    (torsion : ∀ s : ℤ, 0 < s →
      (Nat.card (HilbertTorsion V s) : ℤ) = s^(2*(4*m)))
    (nonneg : ∀ t : ℕ, cutoff < t → 0 ≤ P.eval (t : ℤ))
    (rr : ∀ t : ℕ, cutoff < t → (P.eval (t : ℤ))^2 =
      (Nat.card {p : V × V //
        hilbertSegreDual ((2*(level m : ℤ)*t) • hilbertSegreGraph p) = 0} : ℤ)) :
    P = C ((3 : ℤ)^(4*m)) * (C (2*(level m : ℤ)) * X)^(8*m) := by
  have values (t : ℕ) (ht : cutoff < t) :
      P.eval (t : ℤ) = (hilbertG m t : ℤ) := by
    have hn : 0 < level m := Nat.zero_lt_of_lt (level_large m)
    have ht' : 0 < t := Nat.zero_lt_of_lt ht
    have h := graph_euler (nonneg t ht)
      ((rr t ht).trans (hilbertSegreKernel_degree torsion _ (by positivity)))
    rw [show 2*(4*m) = 8*m by omega] at h
    simpa [hilbertG] using h
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective
    (f := fun n : ℕ => ((cutoff + n + 1 : ℕ) : ℤ)) ?_).mono ?_
  · intro i j hij
    dsimp at hij
    omega
  · rintro _ ⟨n,rfl⟩
    change P.eval _ = Polynomial.eval _ _
    rw [values _ (by omega)]
    simp [hilbertG]

end Q473Plus.Effect.Payload
