import Q473VolumeDiscMarkedPower
import Q473VolumeTransverseImage

namespace Q473Plus.Cad

theorem volume_transverse_marked_power {K : Type} [Field K]
    (ζ : Kˣ) (period e m : ℕ) (ord : orderOf ζ = period) (hp : 0 < period)
    (he : e ∣ period) (hne : 0 < e) (marked : Prop) (hm : marked) :
    ∃ E : PowerSeries K ≃+* volumeDiscRescaleFixed ζ e,
      ∃ φ : PowerSeries K →+* volumeDiscRescaleFixed ζ e,
      (E PowerSeries.X : PowerSeries K) = PowerSeries.X ^ (period / e) ∧
      φ PowerSeries.X = E (PowerSeries.X ^ e) ∧
      (φ (PowerSeries.X ^ m) : PowerSeries K) = PowerSeries.X ^ (period * m) ∧
      (∀ j : ℕ, E PowerSeries.X ^ j ∣ φ (PowerSeries.X ^ m) ↔ j ≤ m * e) ∧
      ∀ a : volumeDiscRescaleFixed ζ e, ¬ E PowerSeries.X ∣ a →
        E PowerSeries.X ^ (m * e) ∣ φ (markedLocalEquation marked PowerSeries.X ^ m) * a ∧
        ¬ E PowerSeries.X ^ (m * e + 1) ∣ φ (markedLocalEquation marked PowerSeries.X ^ m) * a := by
  obtain ⟨E, _, hw, hx⟩ := volume_transverse_image ζ period e ord hp he hne
    (Nat.div_pos (Nat.le_of_dvd hp he) hne)
  let φ := E.toRingHom.comp (PowerSeries.expand e hne.ne' (R := K)).toRingHom
  have eq : φ PowerSeries.X = E (PowerSeries.X ^ e) := by
    change E (PowerSeries.expand e hne.ne' PowerSeries.X) = _
    simp
  have image : (volumeDiscRescaleFixed ζ e).subtype (φ PowerSeries.X) =
      PowerSeries.X ^ period := by
    rw [eq]
    exact hx
  obtain ⟨w, hw', _, orders, exactOrder⟩ :=
    volume_disc_marked_power ζ period e m ord hp he hne (volumeDiscRescaleFixed ζ e)
      (by intro f; rw [volumeDiscRescaleFixed_iff]) φ PowerSeries.X image marked hm
  have same : w = E PowerSeries.X := Subtype.ext (hw'.trans hw.symm)
  subst w
  refine ⟨E, φ, hw, eq, ?_, orders, exactOrder⟩
  change (volumeDiscRescaleFixed ζ e).subtype (φ (PowerSeries.X ^ m)) = _
  rw [map_pow, map_pow, image, pow_mul]

end Q473Plus.Cad
