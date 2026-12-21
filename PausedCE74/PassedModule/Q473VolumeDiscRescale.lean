import Q473VolumeDiscFixedParameter

namespace Q473Plus.Cad
noncomputable section
variable {K : Type*} [Field K]

def volumeDiscRescaleFixed (ζ : Kˣ) (e : ℕ) : Subring (PowerSeries K) where
  carrier := {f | ∀ a : ℕ, PowerSeries.rescale (((ζ ^ e) ^ a : Kˣ) : K) f = f}
  zero_mem' := fun _ => map_zero _
  one_mem' := fun _ => map_one _
  add_mem' := by
    intro f g hf hg a
    rw [map_add, hf a, hg a]
  mul_mem' := by
    intro f g hf hg a
    rw [map_mul, hf a, hg a]
  neg_mem' := by
    intro f hf a
    rw [map_neg, hf a]

theorem volumeDiscRescaleFixed_iff (ζ : Kˣ) (e : ℕ) (f : PowerSeries K) :
    f ∈ volumeDiscRescaleFixed ζ e ↔
      ∀ a n : ℕ, (((ζ ^ e) ^ a : Kˣ) : K) ^ n * PowerSeries.coeff n f =
        PowerSeries.coeff n f := by
  change (∀ a : ℕ, PowerSeries.rescale (((ζ ^ e) ^ a : Kˣ) : K) f = f) ↔ _
  constructor
  · intro h a n
    simpa only [PowerSeries.coeff_rescale, mul_comm] using
      congrArg (PowerSeries.coeff n) (h a)
  · intro h a
    ext n
    simpa only [PowerSeries.coeff_rescale, mul_comm] using h a n

theorem volumeDiscRescaleParameter (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m)
    (hm : 0 < m) (he : e ∣ m) (hp : 0 < e) :
    ∃ w : volumeDiscRescaleFixed ζ e,
      (w : PowerSeries K) = PowerSeries.X ^ (m / e) ∧
      (w : PowerSeries K) ^ e = PowerSeries.X ^ m ∧
      ∃! g : ℕ → K, rootDiscExpand (m / e) g =
        fun n => PowerSeries.coeff n (w : PowerSeries K) := by
  obtain ⟨w, hw, hpow, hcoeff⟩ := volume_disc_fixed_parameter ζ m e ord hm he hp
    (volumeDiscRescaleFixed ζ e) (volumeDiscRescaleFixed_iff ζ e)
  rw [map_pow] at hpow
  exact ⟨w, hw, hpow, hcoeff⟩

end
end Q473Plus.Cad
