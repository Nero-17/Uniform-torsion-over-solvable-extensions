import Q473VolumeChartRangeEquiv

namespace Q473Plus.Cad
variable {J C : Type} {F : J → Type} [∀ j, CommRing (F j)] [∀ j, Module ℂ (F j)]
    (S : Submodule ℂ (∀ j, F j)) (tag : J → Option C) (c : C)

theorem volumeBranchGermKernel_iff (a : S) :
    a ∈ LinearMap.ker (volumeBranchRestriction S tag c) ↔
      ∀ j : {j // tag j = some c}, ∀ p : PrimeSpectrum (F j.val),
        algebraMap (F j.val) (Localization.AtPrime p.asIdeal) (a.val j.val) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h j p
    have he : a.val j.val = 0 := congrFun h j
    rw [he, map_zero]
  · intro h
    funext j
    change a.val j.val = 0
    apply volumeThickGerm_injective (F j.val)
    funext p
    exact (h j p).trans
      (map_zero (algebraMap (F j.val) (Localization.AtPrime p.asIdeal))).symm

theorem volumeBranchGermKernel_rank (V : Submodule ℂ S)
    (hv : ∀ a : S, a ∈ V ↔ ∀ j : {j // tag j = some c},
      ∀ p : PrimeSpectrum (F j.val),
        algebraMap (F j.val) (Localization.AtPrime p.asIdeal) (a.val j.val) = 0) :
    Module.finrank ℂ (S ⧸ V) =
      Module.finrank ℂ (LinearMap.range (volumeBranchRestriction S tag c)) := by
  have he : V = LinearMap.ker (volumeBranchRestriction S tag c) := by
    ext a
    exact (hv a).trans (volumeBranchGermKernel_iff S tag c a).symm
  rw [he]
  exact (volumeBranchRestriction S tag c).quotKerEquivRange.finrank_eq

end Q473Plus.Cad
