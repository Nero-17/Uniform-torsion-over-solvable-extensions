import Q473VolumeDiscFixedParameter
import Q473VolumeFixedParameterOrder

namespace Q473Plus.Cad

theorem volume_disc_parameter_order {K : Type*} [Field K]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e) (A : Subring (PowerSeries K))
    (fixed : ∀ f : PowerSeries K, f ∈ A ↔
      ∀ a n : ℕ, (((ζ ^ e) ^ a : Kˣ) : K) ^ n * PowerSeries.coeff n f =
        PowerSeries.coeff n f) :
    ∃ w x : A, A.subtype w = (PowerSeries.X : PowerSeries K) ^ (m / e) ∧
      A.subtype x = (PowerSeries.X : PowerSeries K) ^ m ∧
      x = w ^ e ∧ (∀ a : ℕ, w ^ a ∣ x ↔ a ≤ e) ∧
      ∀ b : ℕ, e ∣ b → ∀ a : ℕ, w ^ a ∣ x ^ (b / e) ↔ a ≤ b := by
  obtain ⟨w, hw, hx, _⟩ := volume_disc_fixed_parameter ζ m e ord hm he hp A fixed
  have hn : ¬ IsUnit (PowerSeries.X : PowerSeries K) := by
    intro hu
    have h := hu.map (PowerSeries.constantCoeff : PowerSeries K →+* K)
    simpa using h
  refine ⟨w, w ^ e, hw, hx, ?_⟩
  exact volume_fixed_parameter_order A.subtype (fun _ _ h => Subtype.ext h)
    hx hw he hm hp PowerSeries.X_ne_zero hn

end Q473Plus.Cad
