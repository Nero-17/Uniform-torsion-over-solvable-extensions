import Mathlib

namespace Q473.CE74.Span1349
open Module Submodule
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable def short (L : Set V) (r : ℝ) :=
  Submodule.span ℝ {x : V | x ∈ L ∧ ‖x‖ ≤ r}

/-- The minimum is attained and is the least radius reaching rank n. -/
def Minimum (L : Set V) (n : ℕ) (r : ℝ) : Prop :=
  IsLeast {t : ℝ | n ≤ finrank ℝ (short L t)} r

theorem span_gap {L : Set V} {i : ℕ} {a b : ℝ}
    (ha : Minimum L i a) (hb : Minimum L (i+1) b) (gap : a < b) :
    i ≤ finrank ℝ (short L a) ∧ ∀ x ∈ L, ‖x‖ < b → x ∈ short L a := by
  have hi : i ≤ finrank ℝ (short L a) := ha.1
  refine ⟨hi, ?_⟩
  intro x hx hlen
  by_contra hout
  have hle : short L a ≤ short L (max a ‖x‖) :=
    Submodule.span_mono (fun y hy => ⟨hy.1, hy.2.trans (le_max_left _ _)⟩)
  have hx' : x ∈ short L (max a ‖x‖) :=
    Submodule.subset_span (show x ∈ {y : V | y ∈ L ∧ ‖y‖ ≤ max a ‖x‖} from
      ⟨hx, le_max_right _ _⟩)
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge hle (fun h => hout (h hx')))
  exact (not_le_of_gt (max_lt gap hlen)) (hb.2 (show i + 1 ≤ finrank ℝ
    (short L (max a ‖x‖)) from Nat.succ_le_of_lt (lt_of_le_of_lt hi hlt)))

end Q473.CE74.Span1349
