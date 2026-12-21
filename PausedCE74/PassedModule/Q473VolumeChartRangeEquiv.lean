import Q473VolumeChartProjection
import Q473VolumeChartGermSeparation

namespace Q473Plus.Cad
open scoped Classical

variable {J C : Type} {F : J → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (S : Submodule ℂ (∀ j, F j)) (tag : J → Option C)
    (stable : ∀ (c : C) (a : S), (fun j => if tag j = some c then a.val j else 0) ∈ S)
    (c : C)

noncomputable def volumeBranchRestriction :
    S →ₗ[ℂ] (∀ j : {j // tag j = some c}, F j.val) where
  toFun a j := a.val j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem volumeBranchExtension_zero
    (a : LinearMap.range (volumeChartProjection S tag stable c))
    (j : J) (h : tag j ≠ some c) : a.val.val j = 0 := by
  obtain ⟨b, hb⟩ := a.property
  rw [← hb]
  exact if_neg h

noncomputable def volumeChartRangeEquiv :
    LinearMap.range (volumeChartProjection S tag stable c) ≃ₗ[ℂ]
      LinearMap.range (volumeBranchRestriction S tag c) := by
  let f := (volumeBranchRestriction S tag c).rangeRestrict.comp
    (LinearMap.range (volumeChartProjection S tag stable c)).subtype
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext j
    by_cases hj : tag j = some c
    · exact congrFun (congrArg Subtype.val h) ⟨j, hj⟩
    · exact (volumeBranchExtension_zero S tag stable c a j hj).trans
        (volumeBranchExtension_zero S tag stable c b j hj).symm
  · rintro ⟨_, a, rfl⟩
    refine ⟨⟨volumeChartProjection S tag stable c a, a, rfl⟩, ?_⟩
    apply Subtype.ext
    funext j
    change (if tag j.val = some c then a.val j.val else 0) = a.val j.val
    exact if_pos j.property

theorem volumeChartRange_finrank :
    Module.finrank ℂ (LinearMap.range (volumeChartProjection S tag stable c)) =
      Module.finrank ℂ (LinearMap.range (volumeBranchRestriction S tag c)) :=
  (volumeChartRangeEquiv S tag stable c).finrank_eq

end Q473Plus.Cad
