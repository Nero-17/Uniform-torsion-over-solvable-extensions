import Q473VolumeDiscRescaleCoordinates
namespace Q473Plus.Cad

theorem volume_disc_cofinal_powers {K : Type*} [Field K]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e) :
    ∃ w x : volumeDiscRescaleFixed ζ e,
      (w : PowerSeries K) = PowerSeries.X ^ (m / e) ∧
      (x : PowerSeries K) = PowerSeries.X ^ m ∧
      ∀ n : ℕ, x ^ n = w ^ (e * n) ∧
        Ideal.span ({x ^ n} : Set (volumeDiscRescaleFixed ζ e)) ≤
          Ideal.span ({w ^ n} : Set (volumeDiscRescaleFixed ζ e)) ∧
        Ideal.span ({w ^ (e * n)} : Set (volumeDiscRescaleFixed ζ e)) ≤
          Ideal.span ({x ^ n} : Set (volumeDiscRescaleFixed ζ e)) := by
  obtain ⟨w, x, hw, hx, hxw, _⟩ :=
    volume_disc_rescale_exact_order ζ m e ord hm he hp
  refine ⟨w, x, hw, hx, ?_⟩
  intro n
  have h : x ^ n = w ^ (e * n) := by rw [hxw, pow_mul]
  refine ⟨h, ?_, by rw [h]⟩
  rw [h, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow w (by simpa using Nat.mul_le_mul_right n hp)

end Q473Plus.Cad
