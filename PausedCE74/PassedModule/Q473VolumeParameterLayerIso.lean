import Q473VolumeDVRLayers
namespace Q473Plus.Cad

theorem volume_parameter_layer_iso {R : Type*} [CommRing R] [IsDomain R]
    (w : R) (hw : w ≠ 0) (j : ℕ) :
    Nonempty ((R ⧸ Ideal.span ({w} : Set R)) ≃ₗ[R]
      (↥(Ideal.span ({w ^ j} : Set R)) ⧸
        Submodule.comap (Ideal.span ({w ^ j} : Set R)).subtype
          (Ideal.span ({w ^ (j+1)} : Set R)))) := by
  let I := Ideal.span ({w ^ j} : Set R)
  let J := Submodule.comap I.subtype (Ideal.span ({w ^ (j+1)} : Set R))
  let g : R →ₗ[R] I :=
    { toFun := fun a => ⟨w ^ j * a, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
      map_add' := fun a b => Subtype.ext (mul_add _ _ _)
      map_smul' := fun a b => Subtype.ext (show w ^ j * (a * b) = a * (w ^ j * b) by ring) }
  let f := J.mkQ.comp g
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := J.mkQ_surjective y
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp
      (show (z : R) ∈ Ideal.span ({w ^ j} : Set R) from z.property)
    have he : g a = z := Subtype.ext ha.symm
    exact ⟨a, by change J.mkQ (g a) = J.mkQ z; rw [he]⟩
  have hk : LinearMap.ker f = Ideal.span ({w} : Set R) := by
    ext a
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (g a) : I ⧸ J) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    change w ^ j * a ∈ Ideal.span ({w ^ (j+1)} : Set R) ↔ _
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    simpa only [mul_zero, sub_zero] using volume_power_layer_injective hw j a 0
  have h := f.quotKerEquivOfSurjective hs
  rw [hk] at h
  exact ⟨h⟩

end Q473Plus.Cad