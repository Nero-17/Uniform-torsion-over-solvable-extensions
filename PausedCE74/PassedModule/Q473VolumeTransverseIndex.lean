import Q473VolumeCenterPeriod
import Q473VolumeDVRLayers

namespace Q473Plus.Cad

open Fin.CommRing in
theorem volume_transverse_index {S C : Type} (P : C → Type) (e : C → ℕ)
    [∀ c, NeZero (e c)] (σ : Equiv.Perm S) (center : S → Σ c, P c)
    (chart : ∀ c (p : P c), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (turn : ∀ c p j, σ (chart c p j).val = (chart c p (j + 1)).val)
    (c : C) (p : P c) (j : Fin (e c))
    {R T : Type*} [CommRing R] [IsDomain R] [CommRing T]
    (ι : R →+* T) (hi : Function.Injective ι)
    {x w : R} {u : T} (hw : w ≠ 0) (hu : ¬ IsUnit w)
    {m d : ℕ} (hx : ι x = u ^ m) (hp : ι w = u ^ (m / e c))
    (wrap : (σ ^ m) (chart c p j).val = (chart c p j).val)
    (lower : w ^ d ∣ x) (upper : ¬ w ^ (d+1) ∣ x) :
    d = e c ∧ ∀ k : ℕ,
      (σ ^ k) (chart c p j).val = (chart c p j).val ↔ d ∣ k := by
  have period := volume_center_period P e σ center chart turn c p j
  have h := (volume_dvr_principal_power ι hi hx hp ((period m).mp wrap)
    (dvd_refl (e c))).1
  rw [h, volume_uniformizer_pow_dvd_iff hw hu] at lower upper
  have same : d = e c := by omega
  exact ⟨same, by rw [same]; exact period⟩

#print axioms volume_transverse_index
end Q473Plus.Cad
