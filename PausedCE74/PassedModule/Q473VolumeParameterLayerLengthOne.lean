import Q473VolumeParameterLayerIso
import Q473VolumeResidueFibreCount
namespace Q473Plus.Cad

theorem volume_parameter_layer_length_one {R : Type*} [CommRing R] [IsDomain R]
    (w : R) (hw : w ≠ 0) (j : ℕ) (hm : (Ideal.span ({w} : Set R)).IsMaximal) :
    Module.length R (↥(Ideal.span ({w ^ j} : Set R)) ⧸
      Submodule.comap (Ideal.span ({w ^ j} : Set R)).subtype
        (Ideal.span ({w ^ (j+1)} : Set R))) = 1 := by
  let I := Ideal.span ({w} : Set R)
  letI : I.IsMaximal := hm
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  obtain ⟨E⟩ := volume_parameter_layer_iso w hw j
  rw [← E.length_eq]
  change Module.length R (R ⧸ I) = 1
  have hs : Function.Surjective (algebraMap R (R ⧸ I)) := Ideal.Quotient.mk_surjective
  rw [Module.length_eq_of_surjective (M := R ⧸ I) hs]
  exact Module.length_eq_one _ _

open scoped Classical in
theorem volume_fixed_slice_weight {R : Type} [CommRing R] [IsDomain R]
    (w : R) (hw : w ≠ 0) (hm : (Ideal.span ({w} : Set R)).IsMaximal)
    {K L I C : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Fintype I] (branch : I → C) (c : C)
    (points : {i // branch i = c} ≃ (L →ₐ[K] AlgebraicClosure K))
    (e : C → ℕ) (N : ℕ) :
    ((∑ j ∈ Finset.range (min (e c) N), Module.length R
      (↥(Ideal.span ({w ^ j} : Set R)) ⧸
        Submodule.comap (Ideal.span ({w ^ j} : Set R)).subtype
          (Ideal.span ({w ^ (j+1)} : Set R)))).toNat *
      Fintype.card {i // branch i = c}) = min (e c) N * Module.finrank K L := by
  rw [residue_embedding_cycle_count branch c points]
  simp [volume_parameter_layer_length_one w hw _ hm]

end Q473Plus.Cad