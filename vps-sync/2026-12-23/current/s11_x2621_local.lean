import Mathlib

open Filter CategoryTheory AlgebraicGeometry

namespace Q473.Tower2621

/-- A representative of a dominant rational map on a dense open. -/
def Dominates (X Y : Scheme) : Prop :=
  ∃ (W : Scheme) (i : W ⟶ X) (f : W ⟶ Y),
    IsOpenImmersion i ∧ IsDominant i ∧ IsDominant f

variable {G : Type*} [Group G]

/-- The list is chosen before the open subgroup. -/
def FiniteTargets (cover : Subgroup G → Scheme) (isOpen : Subgroup G → Prop)
    (generalType : Scheme → Prop) (dim : Scheme → ℕ) : Prop :=
  ∃ (C : ℕ) (targets : Set Scheme), targets.Finite ∧
    (∀ Y ∈ targets, 0 < dim Y ∧ generalType Y) ∧
    ∀ J, isOpen J → C < J.index → ∃ Y ∈ targets, Dominates (cover J) Y

/-- Fix the open base B containing H before varying the normal tower.
Only the eventual starting level may depend on the tower. -/
theorem fixed_base (H B : Subgroup G) (hB : 0 < B.index)
    (cover : Subgroup G → Scheme) (smoothProjective : Scheme → Prop)
    (dim : Scheme → ℕ) (vol : Scheme → ℝ)
    (tower : (ℕ → Subgroup G) → Prop)
    (inside : ∀ U, tower U → ∀ᶠ j in atTop, H ⊔ U j ≤ B)
    (relative : ∃ (d : ℕ) (a : ℝ), 0 < d ∧ 0 < a ∧
      ∀ U, tower U → ∀ᶠ j in atTop, ∃ Y, smoothProjective Y ∧ dim Y = d ∧
        Dominates (cover (H ⊔ U j)) Y ∧ a * (H ⊔ U j).relIndex B ≤ vol Y) :
    ∃ (d : ℕ) (c : ℝ), 0 < d ∧ 0 < c ∧
      ∀ U, tower U → ∀ᶠ j in atTop, ∃ Y, smoothProjective Y ∧ dim Y = d ∧
        Dominates (cover (H ⊔ U j)) Y ∧ c * (H ⊔ U j).index ≤ vol Y := by
  obtain ⟨d, a, hd, ha, bound⟩ := relative
  have hb : (0 : ℝ) < B.index := by exact_mod_cast hB
  refine ⟨d, a / B.index, hd, div_pos ha hb, ?_⟩
  intro U hU
  filter_upwards [inside U hU, bound U hU] with j hj hy
  obtain ⟨Y, hs, he, hf, hv⟩ := hy
  refine ⟨Y, hs, he, hf, ?_⟩
  rw [← Subgroup.relIndex_mul_index hj, Nat.cast_mul]
  calc
    _ = a * ((H ⊔ U j).relIndex B : ℝ) := by field_simp
    _ ≤ vol Y := hv

end Q473.Tower2621
