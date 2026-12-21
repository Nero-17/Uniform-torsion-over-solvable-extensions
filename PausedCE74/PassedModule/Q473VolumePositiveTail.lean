import Mathlib
open Filter Topology
namespace Q473Plus.Cad

theorem volume_positive_tail_and_subsequences
    {V : ℕ → ENNReal} {a : ℝ} (ha : 0 < a)
    (lower : ENNReal.ofReal a ≤ liminf V atTop) :
    (∀ᶠ n in atTop, 0 < V n) ∧
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ENNReal.ofReal a ≤ liminf (fun n => V (φ n)) atTop := by
  constructor
  · have hp := (ENNReal.ofReal_pos.mpr ha).trans_le lower
    obtain ⟨b, hb, hpos⟩ := lt_sSup_iff.mp hp
    change ∀ᶠ n in atTop, b ≤ V n at hb
    exact hb.mono fun n hn => hpos.trans_le hn
  · intro φ hφ
    refine lower.trans ?_
    apply sSup_le
    intro b hb
    change ∀ᶠ n in atTop, b ≤ V n at hb
    exact le_liminf_of_le (by isBoundedDefault) (hφ.eventually hb)

end Q473Plus.Cad
