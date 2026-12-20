import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.Abel

namespace Q473.CE74

variable {L : Type*} [LieRing L]

private theorem flipBracket (a b : L) : ⁅a, b⁆ = -⁅b, a⁆ := by
  have h := lie_self (a + b)
  rw [add_lie, lie_add, lie_add, lie_self, lie_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Evaluation of the curvature on the ordered pairs (f,H), (H,e), (e,f).
The source-bracket terms of the degree-two differential cancel on (e,f,H). -/
theorem bianchi_sl2 (e f H : L) :
    ⁅e, ⁅f, H⁆ - (f + f)⁆ + ⁅f, ⁅H, e⁆ - (e + e)⁆ +
      ⁅H, ⁅e, f⁆ - H⁆ = 0 := by
  have h : ⁅e, ⁅f, H⁆⁆ = -⁅H, ⁅e, f⁆⁆ + -⁅f, ⁅H, e⁆⁆ := by
    rw [leibniz_lie, flipBracket ⁅e, f⁆ H, flipBracket e H, lie_neg]
  simp only [lie_sub, lie_add, lie_self, h, flipBracket f e]
  abel

/-- The full cyclic identity before specializing the source to sl₂. -/
theorem bianchi_linear {S : Type*} [LieRing S] (u : S →+ L) (x y z : S) :
    ⁅u x, ⁅u y, u z⁆ - u ⁅y, z⁆⁆ +
    ⁅u y, ⁅u z, u x⁆ - u ⁅z, x⁆⁆ +
    ⁅u z, ⁅u x, u y⁆ - u ⁅x, y⁆⁆ -
    (⁅u ⁅x, y⁆, u z⁆ - u ⁅⁅x, y⁆, z⁆) -
    (⁅u ⁅y, z⁆, u x⁆ - u ⁅⁅y, z⁆, x⁆) -
    (⁅u ⁅z, x⁆, u y⁆ - u ⁅⁅z, x⁆, y⁆) = 0 := by
  have h : ⁅u x, ⁅u y, u z⁆⁆ = -⁅u z, ⁅u x, u y⁆⁆ + -⁅u y, ⁅u z, u x⁆⁆ := by
    rw [leibniz_lie, flipBracket ⁅u x, u y⁆ (u z), flipBracket (u x) (u z), lie_neg]
  have hs : ⁅⁅y, z⁆, x⁆ = -(⁅⁅x, y⁆, z⁆ + ⁅⁅z, x⁆, y⁆) := by
    rw [flipBracket ⁅y, z⁆ x, leibniz_lie, flipBracket y ⁅x, z⁆, flipBracket x z, neg_lie,
      neg_neg]
  simp only [lie_sub, h, hs, map_neg, map_add, flipBracket (u ⁅x, y⁆) (u z),
    flipBracket (u ⁅y, z⁆) (u x), flipBracket (u ⁅z, x⁆) (u y)]
  abel

end Q473.CE74
