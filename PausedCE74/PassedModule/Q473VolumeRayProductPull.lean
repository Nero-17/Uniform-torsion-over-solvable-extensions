import Mathlib
namespace Q473Plus.Cad

theorem volume_ray_coordinate_product {R : Type*} [CommMonoid R] {N : ℕ}
    (z : R) (a : ℕ) (coord : Fin N → R) (v : Fin N → ℕ)
    (orders : ∀ q, z ^ (a * v q) ∣ coord q) (s : Finset (Fin N)) :
    z ^ (a * ∑ q ∈ s, v q) ∣ ∏ q ∈ s, coord q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.sum_insert hq, Finset.prod_insert hq, Nat.mul_add, pow_add]
    exact mul_dvd_mul (orders q) ih

theorem volume_ray_product_pull {R : Type*} [CommMonoid R] {N : ℕ}
    (z : R) (a l d : ℕ) (coord : Fin N → R) (v : Fin N → ℕ)
    (orders : ∀ q, z ^ (a * v q) ∣ coord q) (chart pull : R)
    (factor : (∏ q, coord q) ^ l * z ^ (d * a) * chart ∣ pull) :
    z ^ (l * a * (∑ q, v q) + d * a) * chart ∣ pull := by
  obtain ⟨u, hu⟩ := volume_ray_coordinate_product z a coord v orders Finset.univ
  refine dvd_trans ?_ factor
  rw [hu, mul_pow, ← pow_mul, show a * (∑ q, v q) * l = l * a * (∑ q, v q) by ring, pow_add]
  exact ⟨u ^ l, by ac_rfl⟩

end Q473Plus.Cad
