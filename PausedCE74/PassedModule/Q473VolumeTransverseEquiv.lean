import Q473VolumeTransverseRing
namespace Q473Plus.Cad
noncomputable def volume_transverse_equiv {K : Type*} [Field K]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e) (hd : 0 < m / e) :
    PowerSeries K ≃+* volumeDiscRescaleFixed ζ e := by
  rw [← volume_transverse_expand_range ζ m e ord hm he hp hd]
  let f := (PowerSeries.expand (m / e) hd.ne' (R := K)).toRingHom
  apply RingEquiv.ofBijective f.rangeRestrict
  constructor
  · intro a b h
    have hh : PowerSeries.expand (m / e) hd.ne' a = PowerSeries.expand (m / e) hd.ne' b :=
      congrArg (fun z : f.range => z.val) h
    ext n
    have same := congrArg (PowerSeries.coeff (n * (m / e))) hh
    simpa [PowerSeries.coeff_expand, Nat.mul_div_cancel _ hd] using same
  · intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
end Q473Plus.Cad

