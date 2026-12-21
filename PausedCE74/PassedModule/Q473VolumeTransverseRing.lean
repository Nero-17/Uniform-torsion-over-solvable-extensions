import Q473VolumeDiscRescale
import Mathlib

namespace Q473Plus.Cad

theorem volume_transverse_expand_range {K : Type*} [Field K]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e) (hd : 0 < m / e) :
    (PowerSeries.expand (m / e) hd.ne' (R := K)).toRingHom.range =
      volumeDiscRescaleFixed ζ e := by
  ext f
  rw [volumeDiscRescaleFixed_iff, volume_disc_inertia_fixed ζ m e ord hm he hp]
  have eq (g : PowerSeries K) :
      rootDiscExpand (m / e) (fun n => PowerSeries.coeff n g) =
        fun n => PowerSeries.coeff n (PowerSeries.expand (m / e) hd.ne' g) := by
    funext n
    simp [rootDiscExpand, PowerSeries.coeff_expand]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun n => PowerSeries.coeff n g, eq g, ?_⟩
    intro h hh
    funext n
    have same := congrFun (hh.trans (eq g).symm) (n * (m / e))
    simpa [rootDiscExpand, Nat.mul_div_cancel _ hd] using same
  · rintro ⟨g, hg, _⟩
    refine ⟨PowerSeries.mk g, ?_⟩
    change PowerSeries.expand (m / e) hd.ne' (PowerSeries.mk g) = f
    ext n
    have h := congrFun (eq (PowerSeries.mk g)).symm n
    simpa only [PowerSeries.coeff_mk] using h.trans (by
      simpa only [PowerSeries.coeff_mk] using congrFun hg n)

end Q473Plus.Cad

