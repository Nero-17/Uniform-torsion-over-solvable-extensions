import Q473VolumeDiscRescaleCoordinates

namespace Q473Plus.Cad

theorem volume_transverse_transport {K R : Type*} [Field K] [CommRing R]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e)
    (E : R ≃+* volumeDiscRescaleFixed ζ e) (x : R)
    (hx : (E x : PowerSeries K) = PowerSeries.X ^ m) :
    ∃ w : R, (E w : PowerSeries K) = PowerSeries.X ^ (m / e) ∧
      x = w ^ e ∧ (∀ a : ℕ, w ^ a ∣ x ↔ a ≤ e) ∧
      ∀ b : ℕ, e ∣ b → ∀ a : ℕ, w ^ a ∣ x ^ (b / e) ↔ a ≤ b := by
  obtain ⟨w,y,hw,hy,hpow,hord,hclear⟩ :=
    volume_disc_rescale_exact_order ζ m e ord hm he hp
  have hxy : E x = y := Subtype.ext (hx.trans hy.symm)
  have transport (a : ℕ) (z : R) : E.symm w ^ a ∣ z ↔ w ^ a ∣ E z := by
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨E t, by rw [map_mul, map_pow, E.apply_symm_apply]⟩
    · rintro ⟨t,ht⟩
      refine ⟨E.symm t, ?_⟩
      apply E.injective
      rw [map_mul, map_pow, E.apply_symm_apply, E.apply_symm_apply, ht]
  refine ⟨E.symm w, ?_, ?_, ?_, ?_⟩
  · rw [E.apply_symm_apply]
    exact hw
  · apply E.injective
    rw [map_pow, E.apply_symm_apply, hxy, hpow]
  · intro a
    rw [transport, hxy]
    exact hord a
  · intro b hb a
    rw [transport, map_pow, hxy]
    exact hclear b hb a

#print axioms volume_transverse_transport
end Q473Plus.Cad
