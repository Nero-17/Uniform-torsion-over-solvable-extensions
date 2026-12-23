import Mathlib

namespace Q473.Component2715

open MulAction

variable (G : Type*) [Group G] {X : Type*} [MulAction G X] (x : X)

noncomputable def componentEquiv :
    (G ⧸ stabilizer G x) ≃ orbit G x :=
  (orbitEquivQuotientStabilizer G x).symm

theorem componentIndex (h : (orbit G x).Finite) :
    (stabilizer G x).FiniteIndex ∧
      (stabilizer G x).index = Nat.card (orbit G x) := by
  letI : Finite (orbit G x) := h.to_subtype
  have hc : (stabilizer G x).index = Nat.card (orbit G x) :=
    Nat.card_congr (componentEquiv G x)
  haveI : Nonempty (orbit G x) := ⟨⟨x, ⟨1, one_smul G x⟩⟩⟩
  exact ⟨⟨by rw [hc]; exact Nat.card_pos.ne'⟩, hc⟩

end Q473.Component2715
