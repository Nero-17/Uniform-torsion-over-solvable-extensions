import Q473Plus.Volume.Atlas
import Q473VolumeChartGermSeparation
import Q473VolumeChartRangeEquiv

open Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
open scoped Classical
variable {A I C : Type} [AddCommGroup A] [Module ℂ A]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    [∀ i, IsDomain (R i)] {chart : ∀ i, A →ₗ[ℂ] R i} {x : ∀ i, R i} {m : ℕ}
    (B : BoundaryAtlas chart x m)

theorem volumeAtlasGerm_zero (s : B.sections)
    (h : ∀ i (p : PrimeSpectrum (Fibre x i)),
      algebraMap (Fibre x i) (Localization.AtPrime p.asIdeal) (s.val i) = 0) :
    s = 0 :=
  volumeChartGerm_zero (F := Fibre x) B.sections s h

theorem volumeAtlasBranch_localRepresentative (tag : I → Option C) (c : C)
    (s : LinearMap.range (volumeBranchRestriction B.sections tag c)) :
    ∃ a : ∀ i, Fibre x i,
      a ∈ matchingSpace x B.left B.right B.f B.g (fun o => B.π o (B.ample o)) ∧
      ∀ j : {j // tag j = some c}, a j.val = s.val j := by
  obtain ⟨a, ha⟩ := s.property
  exact ⟨a.val, a.property, fun j => congrFun ha j⟩

theorem volumeAtlasBranch_germ_injective (tag : I → Option C) (c : C) :
    Function.Injective
      (fun s : LinearMap.range (volumeBranchRestriction B.sections tag c) =>
        fun j : {j // tag j = some c} => fun p : PrimeSpectrum (Fibre x j.val) =>
          algebraMap (Fibre x j.val) (Localization.AtPrime p.asIdeal) (s.val j)) := by
  intro a b h
  apply Subtype.ext
  funext j
  exact volumeThickGerm_injective (Fibre x j.val) (congrFun h j)

end Q473Plus.Cad
