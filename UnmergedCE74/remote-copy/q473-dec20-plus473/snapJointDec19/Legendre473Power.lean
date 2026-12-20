import Mathlib

namespace Q473Plus.Lie

variable {E : Type*} [AddCommGroup E]

def terminal19Power (g : ℕ) : E →+ (Fin g → E) where
  toFun x := fun _ => x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem terminal19Power_injective {g : ℕ} (hg : 0 < g) :
    Function.Injective (terminal19Power (E := E) g) := by
  intro x y h
  exact congrFun h ⟨0, hg⟩

theorem terminal19Power_order {g : ℕ} (hg : 0 < g) (x : E) :
    addOrderOf (terminal19Power g x) = addOrderOf x := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    apply terminal19Power_injective hg
    rw [map_nsmul, map_zero, addOrderOf_nsmul_eq_zero]

theorem terminal19Power_witness {g n : ℕ} (hg : 0 < g)
    (h : ∃ x : E, addOrderOf x = n) :
    ∃ y : Fin g → E, addOrderOf y = n := by
  obtain ⟨x, hx⟩ := h
  exact ⟨terminal19Power g x, (terminal19Power_order hg x).trans hx⟩

end Q473Plus.Lie
