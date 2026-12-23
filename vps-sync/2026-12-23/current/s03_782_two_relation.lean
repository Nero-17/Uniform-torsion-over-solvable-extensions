import s03_782_orbit
import s03_778_group_iso

namespace Q473.CE74.TwoRelation782
open Q473.Blocks782
open scoped commutatorElement

local notation "K₂" => ZMod 2
local notation "W₂" => V K₂

abbrev T (v : W₂) : symp K₂ := Orbit782.trans v 1

theorem square (x : W₂) : T x ^ 2 = 1 := by
  rw [pow_two]
  apply Subtype.ext
  apply Equiv.ext
  intro y
  change Move782.T x 1 (Move782.T x 1 y) = y
  have h := Move782.undo x 1 y
  rw [show -(1 : K₂) = 1 by decide] at h
  exact h

private theorem twice (x : W₂) : T x * T x = 1 := by
  simpa only [pow_two] using square x

private theorem slide (g : symp K₂) (x : W₂) :
    g * T x = T (g.val x) * g := by
  obtain ⟨add, smul, _⟩ := Conj782.linear_and_conjugate g.val g.property
  apply Subtype.ext
  apply Equiv.ext
  intro y
  change g.val (y + (1 * Move782.B x y) • x) =
    g.val y + (1 * Move782.B (g.val x) (g.val y)) • g.val x
  have pres : Move782.B (g.val x) (g.val y) = Move782.B x y := g.property x y
  rw [add, smul, pres]

private theorem cancel_pair (a b z : W₂) (hz : Move782.B z b = 0) :
    T a * T z * (T b * T z) = T a * T b := by
  have fix : (T z).val b = b := by
    change b + (1 * Move782.B z b) • z = b
    simp [hz]
  rw [← mul_assoc, mul_assoc (T a) (T z) (T b), slide (T z) b, fix,
    mul_assoc (T a) (T b * T z), mul_assoc (T b), twice, mul_one]

private theorem triple (a b : W₂) (h : Move782.B a b = 1) :
    T a * T b * T a = T (b + a) := by
  have act : (T a).val b = b + a := by
    change b + (1 * Move782.B a b) • a = b + a
    simp [h]
  rw [slide (T a) b, act, mul_assoc, twice, mul_one]

theorem two_relation (u v z : W₂) (h : Move782.B u v = 1)
    (hu : Move782.B z u = 0) (hv : Move782.B z v = 0) :
    ⁅T v * T z, T u * T z⁆ = T u * T v := by
  have rev : Move782.B v u = 1 := by
    rw [show Move782.B v u = -Move782.B u v by unfold Move782.B; ring, h]
    decide
  have braid : T v * T u * T v = T u * T v * T u := by
    rw [triple v u rev, triple u v h, add_comm u v]
  have inv (a : W₂) : (T a)⁻¹ = T a := inv_eq_of_mul_eq_one_right (twice a)
  rw [commutatorElement_def, mul_assoc (T v * T z * (T u * T z)),
    ← mul_inv_rev, cancel_pair v u z hu, cancel_pair u v z hv,
    mul_inv_rev, inv v, inv u, ← mul_assoc, braid, mul_assoc (T u * T v), twice, mul_one]

#print axioms two_relation
end Q473.CE74.TwoRelation782
