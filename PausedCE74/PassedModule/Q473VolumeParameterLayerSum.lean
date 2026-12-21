import Q473VolumeParameterLayerIso
namespace Q473Plus.Cad
open Module
theorem volume_parameter_layer_sum {k R : Type} [Field k] [CommRing R]
    [Algebra k R] [IsDomain R] (w : R) (hw : w ≠ 0) (e N : ℕ) :
    (∑ j ∈ Finset.range (min e N), finrank k
      ((Ideal.span ({w ^ j} : Set R)) ⧸
        Submodule.comap (Ideal.span ({w ^ j} : Set R)).subtype
          (Ideal.span ({w ^ (j+1)} : Set R)))) =
      min e N * finrank k (R ⧸ Ideal.span ({w} : Set R)) := by
  classical
  calc
    _ = ∑ _j ∈ Finset.range (min e N), finrank k (R ⧸ Ideal.span ({w} : Set R)) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      obtain ⟨iso⟩ := volume_parameter_layer_iso w hw j
      exact (iso.restrictScalars k).finrank_eq.symm
    _ = _ := by simp
end Q473Plus.Cad
