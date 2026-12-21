import Mathlib

open Filter
namespace Q473Volume

theorem ray_cofinal_degrees {ι : Type*} (S : Finset ι)
    (step : ι → ℕ) (hs : ∀ i ∈ S, 0 < step i) (q₀ : ℕ) (h₀ : 0 < q₀) :
    ∃ q : ℕ, 0 < q ∧ q₀ ∣ q ∧ ∀ (k : ℕ → ℕ),
      Tendsto k atTop atTop → Tendsto (fun a => q * k a) atTop atTop ∧
      (∀ᶠ a in atTop, 0 < q * k a) ∧
      ∀ a, q₀ ∣ q * k a ∧ ∀ i ∈ S, step i ∣ q * k a ∧
        (q * k a / step i) * step i = q * k a := by
  classical
  have hp : 0 < ∏ i ∈ S, step i := Finset.prod_pos hs
  refine ⟨q₀ * ∏ i ∈ S, step i, Nat.mul_pos h₀ hp, dvd_mul_right _ _, ?_⟩
  intro k hk
  have ht : Tendsto (fun a => (q₀ * ∏ i ∈ S, step i) * k a) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 hk b] with a ha
    exact ha.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos h₀ hp))
  refine ⟨ht, ht.eventually (eventually_gt_atTop 0), ?_⟩
  intro a
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_⟩
  intro i hi
  have hd : step i ∣ (q₀ * ∏ j ∈ S, step j) * k a :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem step hi) _) _
  exact ⟨hd, Nat.div_mul_cancel hd⟩

end Q473Volume
