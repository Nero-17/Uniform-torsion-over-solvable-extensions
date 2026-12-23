import Mathlib

namespace Q473.CE74.KernelPairB

variable {E : Type*} [AddCommGroup E] (O : AddSubgroup E) (Z : E →+ E) (p : ℕ)

def scale : E →+ E where
  toFun v := (p ^ 2) • v
  map_zero' := smul_zero _
  map_add' := smul_add _

def residual : (O × O) →+ E where
  toFun a := (a.2 : E) - Z (a.1 : E)
  map_zero' := by simp
  map_add' := by
    intro a b
    change ((a.2 : E) + b.2) - Z ((a.1 : E) + b.1) = ((a.2 : E) - Z a.1) + ((b.2 : E) - Z b.1)
    rw [map_add]
    abel

noncomputable def reduction : (O × O) →+ E ⧸ (scale (E := E) p).range :=
  (QuotientAddGroup.mk' _).comp (residual O Z)

theorem scaled_iff (a : O × O) :
    a ∈ (reduction O Z p).ker ↔
      ∃ u v : E, (u, Z u + (p ^ 2) • v) = ((a.1 : E), (a.2 : E)) := by
  rw [AddMonoidHom.mem_ker]
  change QuotientAddGroup.mk ((a.2 : E) - Z (a.1 : E)) =
    (0 : E ⧸ (scale (E := E) p).range) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨v, hv⟩
    change (p ^ 2) • v = (a.2 : E) - Z (a.1 : E) at hv
    refine ⟨a.1, v, ?_⟩
    rw [hv, add_comm (Z _), sub_add_cancel]
  · rintro ⟨u, v, h⟩
    obtain ⟨rfl, hy⟩ := Prod.mk.inj h
    refine ⟨v, ?_⟩
    change (p ^ 2) • v = (a.2 : E) - Z (a.1 : E)
    rw [← hy, add_sub_cancel_left]

theorem scaled_index :
    (reduction O Z p).ker.index = Nat.card (reduction O Z p).range := by
  exact Nat.card_congr
    (QuotientAddGroup.quotientKerEquivRange (reduction O Z p)).toEquiv

end Q473.CE74.KernelPairB
