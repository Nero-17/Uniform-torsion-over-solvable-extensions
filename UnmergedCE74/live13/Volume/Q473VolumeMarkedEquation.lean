import Mathlib
open Module Filter
namespace Q473Plus.Cad
open scoped Classical
noncomputable def markedLocalEquation {R : Type*} [CommRing R]
    (marked : Prop) (x : R) : R := if marked then x else 1

theorem markedLocalEquation_overlap {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* T) (g : S →+* T) (x : R) (y : S) (a b : Prop)
    (same : Associated (f x) (g y))
    (apart : ¬ (a ↔ b) → IsUnit (f x) ∧ IsUnit (g y)) :
    Associated (f (markedLocalEquation a x)) (g (markedLocalEquation b y)) := by
  by_cases ha : a
  · by_cases hb : b
    · simpa [markedLocalEquation, ha, hb] using same
    · have h := (apart (by simp [ha, hb])).1
      simpa [markedLocalEquation, ha, hb] using (associated_one_iff_isUnit.mpr h)
  · by_cases hb : b
    · have h := (apart (by simp [ha, hb])).2
      simpa [markedLocalEquation, ha, hb] using (associated_one_iff_isUnit.mpr h).symm
    · simp [markedLocalEquation, ha, hb]

theorem markedLocalEquation_power {R : Type*} [CommRing R] (a : Prop) (x : R) (m : ℕ) :
    markedLocalEquation a x ^ m = markedLocalEquation a (x^m) := by
  by_cases ha : a <;> simp [markedLocalEquation, ha]
end Q473Plus.Cad
