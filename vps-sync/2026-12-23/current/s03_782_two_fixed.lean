import s03_782_orbit
import s03_778_group_iso

namespace Q473.CE74.TwoFixed782
open Matrix Q473.Blocks782 Q473Plus.Surface778 Q473Plus.Surface778.GroupIso

theorem two_fixed (z : Reduction.Blocks → ZMod 2) :
    (∀ u v : V (ZMod 2), u ≠ 0 → v ≠ 0 →
      (Φ (ZMod 2) (Orbit782.trans u 1 * Orbit782.trans v 1)).val *ᵥ z = z) ↔
      z = 0 := by
  constructor
  · obtain ⟨x, rfl⟩ := (C (ZMod 2)).surjective z
    intro h
    suffices hx : x = 0 by rw [hx, map_zero]
    by_cases hx : x = 0
    · exact hx
    have self : (Orbit782.trans x 1).val x = x := by
      change Move782.T x 1 x = x
      simp [Move782.T, Move782.self]
    apply (Orbit782.fixed x).mp
    intro u a
    by_cases hu : u = 0
    · subst u
      rw [Orbit782.trans_zero] <;> rfl
    have hp := h u x hu hx
    rw [apply_coords] at hp
    have he := (C (ZMod 2)).injective hp
    change (Orbit782.trans u 1).val ((Orbit782.trans x 1).val x) = x at he
    rw [self] at he
    change x + (1 * Move782.B u x) • u = x at he
    rw [one_mul] at he
    have hz : Move782.B u x • u = 0 := add_left_cancel (he.trans (add_zero x).symm)
    change x + (a * Move782.B u x) • u = x
    rw [mul_smul, hz, smul_zero, add_zero]
  · rintro rfl u v _ _
    exact Matrix.mulVec_zero _

end Q473.CE74.TwoFixed782
