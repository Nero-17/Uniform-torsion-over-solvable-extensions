import Q473VolumeDiscFixedParameter
import Mathlib

namespace Q473Plus.Cad

def volumeDiscInertiaRing {K : Type*} [Field K] (ζ : Kˣ) (e : ℕ) :
    Subring (PowerSeries K) where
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

theorem volume_disc_inertia_ring_mem {K : Type*} [Field K] (ζ : Kˣ) (e : ℕ)
    (f : PowerSeries K) :
    f ∈ volumeDiscInertiaRing ζ e ↔
      ∀ a n : ℕ, (((ζ ^ e) ^ a : Kˣ) : K) ^ n * PowerSeries.coeff n f =
        PowerSeries.coeff n f := by
  constructor
  · intro h a n
    have ha : PowerSeries.rescale (((ζ ^ e) ^ a : Kˣ) : K) f = f := h a
    simpa only [PowerSeries.coeff_rescale, mul_comm] using
      congrArg (PowerSeries.coeff n) ha
  · intro h a
    ext n
    simpa only [PowerSeries.coeff_rescale, mul_comm] using h a n

theorem volume_disc_rescale_parameter {K : Type*} [Field K] (ζ : Kˣ)
    (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m) (he : e ∣ m) (hp : 0 < e) :
    ∃ w : volumeDiscInertiaRing ζ e,
      (volumeDiscInertiaRing ζ e).subtype w = (PowerSeries.X : PowerSeries K) ^ (m / e) ∧
      (volumeDiscInertiaRing ζ e).subtype (w ^ e) = (PowerSeries.X : PowerSeries K) ^ m ∧
      ∃! g : ℕ → K, rootDiscExpand (m / e) g =
        fun n => PowerSeries.coeff n ((volumeDiscInertiaRing ζ e).subtype w) :=
  volume_disc_fixed_parameter ζ m e ord hm he hp _ (volume_disc_inertia_ring_mem ζ e)

end Q473Plus.Cad
