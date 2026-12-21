import Q473VolumeThickGerm

namespace Q473Plus.Cad

variable {J : Type*} {F : J → Type*} [∀ j, CommRing (F j)]
    [∀ j, Module ℂ (F j)] (S : Submodule ℂ (∀ j, F j))

theorem volumeChartGerm_injective :
    Function.Injective (fun a : S => fun j => fun p : PrimeSpectrum (F j) =>
      algebraMap (F j) (Localization.AtPrime p.asIdeal) (a.val j)) := by
  intro a b h
  apply Subtype.ext
  funext j
  exact volumeThickGerm_injective (F j) (congrFun h j)

theorem volumeChartGerm_zero (a : S)
    (h : ∀ j (p : PrimeSpectrum (F j)),
      algebraMap (F j) (Localization.AtPrime p.asIdeal) (a.val j) = 0) :
    a = 0 := by
  apply volumeChartGerm_injective S
  funext j p
  exact (h j p).trans (map_zero (algebraMap (F j) (Localization.AtPrime p.asIdeal))).symm

theorem volumeChartGerm_support {C : Type*} (tag : J → Option C) (s : Finset C)
    (outside : ∀ (a : S) j, (¬ ∃ y : ↥s, tag j = some y.val) →
      ∀ p : PrimeSpectrum (F j),
        algebraMap (F j) (Localization.AtPrime p.asIdeal) (a.val j) = 0)
    (a : S) (j : J) (ha : a.val j ≠ 0) : ∃ y : ↥s, tag j = some y.val := by
  by_contra hn
  apply ha
  apply volumeThickGerm_injective (F j)
  funext p
  exact (outside a j hn p).trans
    (map_zero (algebraMap (F j) (Localization.AtPrime p.asIdeal))).symm

end Q473Plus.Cad
