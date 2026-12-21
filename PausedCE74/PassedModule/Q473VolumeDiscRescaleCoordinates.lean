import Q473VolumeDiscRescale
import Q473VolumeDiscParameterOrder

namespace Q473Plus.Cad

theorem volume_disc_rescale_coordinates {K : Type*} [Field K]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e) :
    (∀ f : volumeDiscRescaleFixed ζ e, ∃! g : ℕ → K,
      rootDiscExpand (m / e) g = fun n => PowerSeries.coeff n (f : PowerSeries K)) ∧
    (∀ g : ℕ → K, ∃! f : volumeDiscRescaleFixed ζ e,
      rootDiscExpand (m / e) g = fun n => PowerSeries.coeff n (f : PowerSeries K)) := by
  have iff_mem (f : PowerSeries K) := (volumeDiscRescaleFixed_iff ζ e f).trans
    (volume_disc_inertia_fixed ζ m e ord hm he hp f)
  constructor
  · intro f
    exact (iff_mem _).mp f.property
  · intro g
    let f : PowerSeries K := PowerSeries.mk (rootDiscExpand (m / e) g)
    have hf : rootDiscExpand (m / e) g = fun n => PowerSeries.coeff n f := by
      funext n
      simp [f]
    have hmem : f ∈ volumeDiscRescaleFixed ζ e := by
      apply (iff_mem f).mpr
      refine ⟨g, hf, ?_⟩
      intro h hh
      have hd : 0 < m / e := Nat.div_pos (Nat.le_of_dvd hm he) hp
      funext i
      have eq := congrFun (hh.trans hf.symm) (i * (m / e))
      simpa [rootDiscExpand, hd.ne', Nat.mul_div_cancel _ hd] using eq
    refine ⟨⟨f, hmem⟩, hf, ?_⟩
    intro h hh
    apply Subtype.ext
    ext n
    exact congrFun (hh.symm.trans hf) n

theorem volume_disc_rescale_exact_order {K : Type*} [Field K]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e) :
    ∃ w x : volumeDiscRescaleFixed ζ e,
      (w : PowerSeries K) = PowerSeries.X ^ (m / e) ∧
      (x : PowerSeries K) = PowerSeries.X ^ m ∧
      x = w ^ e ∧ (∀ a : ℕ, w ^ a ∣ x ↔ a ≤ e) ∧
      ∀ b : ℕ, e ∣ b → ∀ a : ℕ, w ^ a ∣ x ^ (b / e) ↔ a ≤ b :=
  volume_disc_parameter_order ζ m e ord hm he hp _ (volumeDiscRescaleFixed_iff ζ e)

end Q473Plus.Cad
