import Mathlib
namespace Q473Plus.Cad

theorem volume_dvr_principal_power {R S : Type*} [CommSemiring R] [CommSemiring S]
    (ι : R →+* S) (hi : Function.Injective ι) {x w : R} {u : S} {m e b : ℕ}
    (hx : ι x = u ^ m) (hw : ι w = u ^ (m / e)) (hem : e ∣ m) (heb : e ∣ b) :
    x = w ^ e ∧ Ideal.span ({x ^ (b / e)} : Set R) = Ideal.span ({w ^ b} : Set R) := by
  have h : x = w ^ e := by
    apply hi
    rw [hx, map_pow, hw, ← pow_mul, Nat.div_mul_cancel hem]
  refine ⟨h, ?_⟩
  rw [h, ← pow_mul, Nat.mul_comm e _, Nat.div_mul_cancel heb]

theorem volume_inertia_character_iff {G : Type*} [Group G] (ζ : G)
    (m e a : ℕ) (ord : orderOf ζ = m) (he : e ∣ m) (hpos : 0 < e) :
    (ζ ^ e) ^ a = 1 ↔ m / e ∣ a := by
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ord]
  calc
    m ∣ e * a ↔ e * (m / e) ∣ e * a := by rw [Nat.mul_comm e (m / e), Nat.div_mul_cancel he]
    _ ↔ m / e ∣ a := Nat.mul_dvd_mul_iff_left hpos

variable {R : Type*} [CommRing R] [IsDomain R]

theorem volume_power_layer_injective {x : R} (hx : x ≠ 0) (j : ℕ) (a b : R) :
    x ^ (j + 1) ∣ x ^ j * a - x ^ j * b ↔ x ∣ a - b := by
  rw [← mul_sub, pow_succ]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero j hx)
    rw [hc, mul_assoc]
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc, mul_assoc]⟩

theorem volume_power_layer_kernel (x : R) (j : ℕ) (a : R) :
    x ^ j ∣ a ↔ ∃ b : R, x ^ (j+1) ∣ a - x ^ j * b := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, by rw [hb, sub_self]; exact dvd_zero _⟩
  · rintro ⟨b, c, hc⟩
    refine ⟨b + x * c, ?_⟩
    rw [mul_add, ← mul_assoc, ← pow_succ, ← hc]
    ring

theorem volume_uniformizer_pow_dvd_iff {w : R} (hw : w ≠ 0) (hu : ¬ IsUnit w) (a b : ℕ) :
    w ^ a ∣ w ^ b ↔ a ≤ b := by
  constructor
  · rintro ⟨r, hr⟩
    by_contra h
    have hba : b + 1 ≤ a := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hba
    have he : w ^ b * 1 = w ^ b * (w * (w ^ k * r)) := by
      calc
        _ = w ^ b := mul_one _
        _ = w ^ a * r := hr
        _ = _ := by rw [hk, pow_add, pow_succ]; ring
    have hunit := mul_left_cancel₀ (pow_ne_zero b hw) he
    exact hu (isUnit_of_dvd_one ⟨_, hunit⟩)
  · exact fun h => pow_dvd_pow w h
end Q473Plus.Cad
