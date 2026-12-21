import Q473VolumeAtlasMask
import Q473VolumeChartRangeEquiv

open Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

variable {A I C : Type} [AddCommGroup A] [Module ℂ A]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {chart : ∀ i, A →ₗ[ℂ] R i} {x : ∀ i, R i} {m : ℕ}
    (B : BoundaryAtlas chart x m) (tag : I → Option C)

theorem volumeAtlasMarkedSupport (s : Finset C)
    (outside : ∀ j, (¬ ∃ y : ↥s, tag j = some y.val) → IsUnit (x j))
    (a : B.sections) (j : I) (ha : a.val j ≠ 0) :
    ∃ y : ↥s, tag j = some y.val := by
  by_contra h
  apply ha
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (a.val j)
  rw [← ht]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [Ideal.span_singleton_eq_top.mpr (outside j h)]
  exact Submodule.mem_top

theorem volumeAtlasTaggedImage
    (apart : ∀ o, tag (B.left o) ≠ tag (B.right o) → IsUnit (B.F o (x (B.left o))))
    (c : C) (b : ∀ j : {j // tag j = some c}, Fibre x j.val) :
    b ∈ LinearMap.range (volumeBranchRestriction B.sections tag c) ↔
      ∀ o (hl : tag (B.left o) = some c) (hr : tag (B.right o) = some c),
        B.f o (b ⟨B.left o, hl⟩) = B.π o (B.ample o) * B.g o (b ⟨B.right o, hr⟩) := by
  constructor
  · rintro ⟨a, rfl⟩ o hl hr
    exact a.property o
  · intro matchOn
    let z : ∀ j, Fibre x j := fun j => if h : tag j = some c then b ⟨j,h⟩ else 0
    have hz : z ∈ B.sections := by
      intro o
      by_cases h : tag (B.left o) = tag (B.right o)
      · by_cases hr : tag (B.right o) = some c
        · have hl := h.trans hr
          simpa only [z, dif_pos hl, dif_pos hr] using matchOn o hl hr
        · have hl : tag (B.left o) ≠ some c := fun he => hr (h.symm.trans he)
          simp [z, hl, hr]
      · exact (volumeAtlasOverlapZero B o (apart o h)).elim _ _
    refine ⟨⟨z,hz⟩, ?_⟩
    funext j
    change z j.val = b j
    simp [z, j.property]

end Q473Plus.Cad
