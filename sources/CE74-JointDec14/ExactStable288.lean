import Q473Plus.CompactTheorem
import ExactJoinLie19Reutenauer

namespace Q473Plus
open Exact Matrix Filter Module

variable {m p : ℕ} [Fact p.Prime] (H : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℤ_[p]))
    [CompactSpace H]

theorem compact_theorem_graded [∀ h, Finite (characterFixed H h)]
    (semi : CompletelyReducible (rationalAction H)) (ref : GradedFreeLieReferences p) :
    ∃ W : Submodule ℚ_[p] (Fin m → ℚ_[p]),
      IsGreatest {V | stableUnder (rationalAction H) ⊤ V ∧ prosolvableOn H V} W ∧
      (∀ V, ∀ h : stableUnder (rationalAction H) ⊤ V,
        V ≤ W ↔ Group.IsSolvable (residualImage H V h)) ∧
      ∃ (a : ℕ → Fin m → ℕ) (r : Fin m → ℚ) (b : Fin m → ℕ → ℚ) (q : ℕ),
        0 < q ∧ (∀ j, Function.Periodic (b j) q) ∧ (∀ n, Monotone (a n)) ∧
        (∀ j, 0 ≤ r j) ∧ Fintype.card {j // 0 < r j} = finrank ℚ_[p] W ∧
        ∀ᶠ n in atTop, Nonempty (characterFixed H n ≃+ (∀ j, ZMod (p ^ a n j))) ∧
          ∀ j, (a n j : ℚ) = r j * 2^n + b j n := by
  exact compact_theorem H semi ref.toFreeLie

#print axioms compact_theorem_graded
end Q473Plus
