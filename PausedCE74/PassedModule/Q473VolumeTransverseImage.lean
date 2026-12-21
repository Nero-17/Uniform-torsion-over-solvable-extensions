import Q473VolumeTransverseRing
namespace Q473Plus.Cad

theorem volume_transverse_image {K : Type*} [Field K]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e) (hd : 0 < m / e) :
    ∃ E : PowerSeries K ≃+* volumeDiscRescaleFixed ζ e,
      (∀ f, (E f : PowerSeries K) = PowerSeries.expand (m / e) hd.ne' f) ∧
      (E PowerSeries.X : PowerSeries K) = PowerSeries.X ^ (m / e) ∧
      (E (PowerSeries.X ^ e) : PowerSeries K) = PowerSeries.X ^ m := by
  let f := (PowerSeries.expand (m / e) hd.ne' (R := K)).toRingHom
  have hr : f.range = volumeDiscRescaleFixed ζ e :=
    volume_transverse_expand_range ζ m e ord hm he hp hd
  let g := f.codRestrict (volumeDiscRescaleFixed ζ e) (fun a => by
    rw [← hr]
    exact ⟨a,rfl⟩)
  have bij : Function.Bijective g := by
    constructor
    · intro a b h
      have hh : PowerSeries.expand (m / e) hd.ne' a =
          PowerSeries.expand (m / e) hd.ne' b := congrArg Subtype.val h
      ext n
      have hs := congrArg (PowerSeries.coeff (n * (m / e))) hh
      simpa [PowerSeries.coeff_expand, Nat.mul_div_cancel _ hd] using hs
    · intro y
      have hy : y.val ∈ f.range := hr.symm ▸ y.property
      obtain ⟨a,ha⟩ := hy
      exact ⟨a,Subtype.ext ha⟩
  let E := RingEquiv.ofBijective g bij
  have hX : (E PowerSeries.X : PowerSeries K) = PowerSeries.X ^ (m / e) := by
    change PowerSeries.expand (m / e) hd.ne' PowerSeries.X = _
    simp
  refine ⟨E, fun _ => rfl, hX, ?_⟩
  rw [map_pow]
  change (E PowerSeries.X : PowerSeries K) ^ e = _
  rw [hX, ← pow_mul, Nat.div_mul_cancel he]

end Q473Plus.Cad
