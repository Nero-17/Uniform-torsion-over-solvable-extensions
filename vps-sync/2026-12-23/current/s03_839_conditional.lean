import Mathlib

namespace Q473.Local839

private theorem ordered {G : Type*} [Group G] (x : G) {a b : ℕ} (hab : a ≤ b) :
    x ^ a = x ^ b ↔ Nat.ModEq (orderOf x) a b := by
  rw [Nat.modEq_iff_dvd' hab, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro e
    refine mul_left_cancel (show x ^ a * x ^ (b-a) = x ^ a * 1 from ?_)
    rw [← pow_add, Nat.add_sub_of_le hab, mul_one, e]
  · intro e
    calc
      x ^ a = x ^ a * x ^ (b-a) := by rw [e, mul_one]
      _ = x ^ b := by rw [← pow_add, Nat.add_sub_of_le hab]

private theorem periodic {G : Type*} [Group G] (x : G) (a b : ℕ) :
    x ^ a = x ^ b ↔ Nat.ModEq (orderOf x) a b := by
  rcases le_total a b with h | h
  · exact ordered x h
  · exact ⟨fun e => ((ordered x h).mp e.symm).symm,
      fun e => ((ordered x h).mpr e.symm).symm⟩

-- Division in the unit group also covers h > a.
theorem ratio {G : Type*} [Group G] (u : G) (d q a h : ℕ)
    (hu : orderOf u = d) (two : (ZMod d)ˣ)
    (ht : (two : ZMod d) = 2) (hq : orderOf two = q) :
    u ^ (2^a : ℕ) / u ^ (2^h : ℕ) = 1 ↔ Nat.ModEq q h a := by
  rw [div_eq_one, periodic, hu, ← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← ht]
  have he : (↑two : ZMod d) ^ a = (↑two : ZMod d) ^ h ↔ two ^ h = two ^ a := by
    constructor
    · intro e
      apply Units.ext
      simpa using e.symm
    · intro e
      simpa using congrArg (fun x : (ZMod d)ˣ => (x : ZMod d)) e.symm
  rw [he, periodic, hq]

variable {R O : Type*} [CommRing R] [CommRing O] [Algebra R O]

-- Project along the generator 1 onto the omega coefficient.
theorem first (im : O →ₗ[R] R) (w : O) (hw : im w = 1)
    (basis : ∀ z : O, ∃ a b : R, z = algebraMap R O a + b • w)
    (v : Oˣ) (t y : R) :
    (∃ a b c : R, y = t * (a * im (v : O) + b * im (w * (v : O))) + t^2 * c)
      ↔ t ∣ y := by
  constructor
  · rintro ⟨a,b,c,rfl⟩
    exact ⟨a * im (v : O) + b * im (w * (v : O)) + t*c, by ring⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨a,b,e⟩ := basis ((z • w) * (↑v⁻¹ : O))
    have f := congrArg (fun x : O => im (x * (v : O))) e
    change im ((z • w) * (↑v⁻¹ : O) * (v : O)) =
      im ((algebraMap R O a + b • w) * (v : O)) at f
    rw [mul_assoc, Units.inv_mul, mul_one, add_mul, ← Algebra.smul_def,
      smul_mul_assoc, map_add, map_smul, map_smul, map_smul, hw] at f
    simp only [smul_eq_mul, mul_one] at f
    exact ⟨a,b,0, by rw [mul_zero, add_zero, ← f]⟩

def second (t x y : R) : Prop := ∃ a b : R, y = t * x * a + t^2 * b

open scoped Classical
theorem second_range (im : O →ₗ[R] R) (h1 : im 1 = 0)
    (v : Oˣ) (hn : v ≠ 1 → IsUnit (im (v : O))) (t y : R) :
    second t (im (v : O)) y ↔ (if v = 1 then t^2 else t) ∣ y := by
  classical
  by_cases e : v = 1
  · subst v
    simp [second, h1, dvd_def]
  rw [if_neg e]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨im (v : O) * a + t*b, by ring⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨k,hk⟩ := hn e
    refine ⟨(↑k⁻¹ : R) * a, 0, ?_⟩
    rw [← hk, mul_zero, add_zero, mul_assoc, ← mul_assoc (k : R), Units.mul_inv, one_mul]

theorem inverse_range (t x y : R) : second t (-x) y ↔ second t x y := by
  constructor <;> rintro ⟨a,b,rfl⟩ <;> exact ⟨-a,b,by ring⟩

theorem colength (r L : ℤ) (h a q : ℕ) :
    4*r*2^h + L + (if Nat.ModEq q h a then 2*L else L) - 4*(2*L) =
      4*r*2^h - 6*L + (if Nat.ModEq q h a then L else 0) := by
  split <;> ring

end Q473.Local839
