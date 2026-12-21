import Q473VolumeDVRLayers
namespace Q473Plus.Cad

theorem volume_fixed_parameter_order {R S : Type*}
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (ι : R →+* S) (hi : Function.Injective ι) {x w : R} {u : S} {m e : ℕ}
    (hx : ι x = u ^ m) (hw : ι w = u ^ (m / e)) (hem : e ∣ m)
    (hm : 0 < m) (he : 0 < e) (hu : u ≠ 0) (hn : ¬ IsUnit u) :
    x = w ^ e ∧ (∀ a : ℕ, w ^ a ∣ x ↔ a ≤ e) ∧
      ∀ b : ℕ, e ∣ b → ∀ a : ℕ, w ^ a ∣ x ^ (b / e) ↔ a ≤ b := by
  have hd : 0 < m / e := Nat.div_pos (Nat.le_of_dvd hm hem) he
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hw
    exact pow_ne_zero _ hu hw.symm
  have hnw : ¬ IsUnit w := by
    intro h
    have hunit := h.map ι
    rw [hw] at hunit
    apply hn
    apply isUnit_of_dvd_one
    exact dvd_trans (dvd_pow_self u hd.ne') (hunit.dvd 1)
  have h := (volume_dvr_principal_power ι hi hx hw hem (dvd_refl e)).1
  refine ⟨h, ?_, ?_⟩
  · intro a
    rw [h, volume_uniformizer_pow_dvd_iff hw0 hnw]
  · intro b hb a
    rw [h, ← pow_mul, Nat.mul_comm e _, Nat.div_mul_cancel hb,
      volume_uniformizer_pow_dvd_iff hw0 hnw]
end Q473Plus.Cad
