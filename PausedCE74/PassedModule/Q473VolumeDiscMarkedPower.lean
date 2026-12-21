import Q473VolumeDiscParameterOrder
import Q473VolumeSNCMarkedOrder

namespace Q473Plus.Cad

theorem volume_disc_marked_power {K : Type} [Field K]
    (ζ : Kˣ) (period e m : ℕ) (ord : orderOf ζ = period) (hp : 0 < period)
    (he : e ∣ period) (hne : 0 < e) (A : Subring (PowerSeries K))
    (fixed : ∀ f : PowerSeries K, f ∈ A ↔
      ∀ a n : ℕ, (((ζ ^ e) ^ a : Kˣ) : K) ^ n * PowerSeries.coeff n f =
        PowerSeries.coeff n f)
    {R : Type} [CommRing R] (φ : R →+* A) (f : R)
    (image : A.subtype (φ f) = (PowerSeries.X : PowerSeries K) ^ period)
    (marked : Prop) (hm : marked) :
    ∃ w : A, A.subtype w = (PowerSeries.X : PowerSeries K) ^ (period / e) ∧
      φ f = w ^ e ∧
      (∀ j : ℕ, w ^ j ∣ φ (f ^ m) ↔ j ≤ m * e) ∧
      ∀ a : A, ¬ w ∣ a →
        w ^ (m * e) ∣ φ (markedLocalEquation marked f ^ m) * a ∧
        ¬ w ^ (m * e + 1) ∣ φ (markedLocalEquation marked f ^ m) * a := by
  obtain ⟨w, x, hw, hx, hxw, _, powers⟩ :=
    volume_disc_parameter_order ζ period e ord hp he hne A fixed
  have same : φ f = x := Subtype.ext (image.trans hx.symm)
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, map_zero] at hw
    exact (pow_ne_zero (period / e) PowerSeries.X_ne_zero) hw.symm
  refine ⟨w, hw, same.trans hxw, ?_, ?_⟩
  · intro j
    rw [map_pow, same]
    have h := powers (m * e) (dvd_mul_left e m) j
    rw [Nat.mul_div_cancel _ hne] at h
    exact h
  · intro a ha
    exact volume_snc_marked_exact_order φ f w hw0 marked hm 1 e m
      (by simpa using same.trans hxw) a ha

end Q473Plus.Cad
