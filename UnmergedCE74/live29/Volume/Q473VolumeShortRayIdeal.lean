import Q473VolumeRayCofinalDegrees

open Filter
namespace Q473Plus.Cad

theorem short_ray_ideal_cofinal {ι P : Type} [Group P]
    (rays : Finset ι) (ρ : ι → P) (ε : ℚ) (a : ℕ) (ha : 0 < a)
    {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : ι → R) (z : ι → S) (u : ι → Sˣ)
    (ram : ∀ i ∈ rays, orderOf (ρ i) ≠ 0 →
      φ (x i) = (u i : S) * z i ^ orderOf (ρ i)) :
    ∃ q : ℕ, 0 < q ∧ ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun n => q * k n) atTop atTop ∧
      ∀ᶠ n in atTop, 0 < q * k n ∧ a ∣ q * k n ∧ ε.den ∣ q * k n ∧
        ∀ i ∈ rays, orderOf (ρ i) ≠ 0 →
          Ideal.span ({φ (x i ^ (q * k n / orderOf (ρ i)))} : Set S) =
            Ideal.span ({z i ^ (q * k n)} : Set S) := by
  obtain ⟨q,hq,h⟩ := ray_cofinal_marked_ideal rays ρ ε a ha
  refine ⟨q,hq,?_⟩
  intro k hk
  obtain ⟨ht,hv⟩ := h k hk
  refine ⟨ht,?_⟩
  filter_upwards [hv] with n hn
  obtain ⟨hp,hd,he,hs,_⟩ := hn
  refine ⟨hp,hd,he,?_⟩
  intro i hi hne
  rw [volume_marked_full_thickness φ (x i) (z i) (u i) (orderOf (ρ i))
    (q * k n / orderOf (ρ i)) (ram i hi hne),
    Nat.mul_comm (orderOf (ρ i)) _, hs i hi hne]

end Q473Plus.Cad
