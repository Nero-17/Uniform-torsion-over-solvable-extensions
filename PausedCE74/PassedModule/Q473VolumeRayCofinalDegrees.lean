import Q473VolumeMarkedIdealPower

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

namespace Q473Plus.Cad

theorem ray_cofinal_marked_ideal {ι P : Type} [Group P]
    (rays : Finset ι) (ρ : ι → P) (ε : ℚ) (a : ℕ) (ha : 0 < a) :
    ∃ q : ℕ, 0 < q ∧ ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun n => q * k n) atTop atTop ∧
      ∀ᶠ n in atTop, 0 < q * k n ∧ a ∣ q * k n ∧ ε.den ∣ q * k n ∧
        (∀ i ∈ rays, orderOf (ρ i) ≠ 0 →
          (q * k n / orderOf (ρ i)) * orderOf (ρ i) = q * k n) ∧
        ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
          (x : R) (z : S) (u : Sˣ) (e : ℕ), φ x = (u : S) * z ^ e →
          Ideal.span ({φ (x ^ (q * k n))} : Set S) =
            Ideal.span ({z ^ (e * (q * k n))} : Set S) := by
  classical
  obtain ⟨q,hq,_,h⟩ := Q473Volume.ray_cofinal_degrees
    (rays.filter fun i => orderOf (ρ i) ≠ 0) (fun i => orderOf (ρ i))
    (fun i hi => Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2)
    (a * ε.den) (Nat.mul_pos ha ε.den_pos)
  refine ⟨q,hq,?_⟩
  intro k hk
  obtain ⟨ht,hp,hd⟩ := h k hk
  refine ⟨ht, ?_⟩
  filter_upwards [hp] with n hn
  refine ⟨hn, dvd_trans (dvd_mul_right _ _) (hd n).1,
    dvd_trans (dvd_mul_left _ _) (hd n).1, ?_, ?_⟩
  · intro i hi hne
    exact ((hd n).2 i (Finset.mem_filter.mpr ⟨hi,hne⟩)).2
  · intro R S _ _ φ x z u e ram
    exact volume_marked_full_thickness φ x z u e (q * k n) ram

end Q473Plus.Cad
