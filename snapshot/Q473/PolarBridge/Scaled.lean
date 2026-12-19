import Q473.PolarBridge.Shear
import Q473.Polar.Intersection
import Q473.Polar.Transport

/-! The scaled transported intersection in four coordinates. -/

namespace Q473.PolarBridge

open Q473.Polar

variable {A : Type*} [NormedRing A] [Algebra ℚ A] {P : ℕ}

theorem scaled_mem_fourthLattice (Z : (A × A) →+ (A × A)) (s : PolarPrime P)
    (L : AddSubgroup A) (r : ℝ) (hZ : ∀ x ∈ L.prod L, Z x ∈ L.prod L)
    {v : Fin 4 → A}
    (hv : v ∈ transportedIntersection (fourthLattice L) (fourthShort L r) (fourT Z s)) :
    s.p • v ∈ fourthLattice L := by
  rw [transportedIntersection_mem] at hv
  have h := (fourT_clear L Z hZ s ((fourT Z s).symm v) hv.1).1
  rwa [LinearEquiv.apply_symm_apply] at h

/-- Re-index a scaled vector by undoing the two integral shears. -/
theorem scaled_pair_iff_unmix (Z : (A × A) →+ (A × A)) (s : PolarPrime P)
    (L : AddSubgroup A) (r : ℝ) (u : (A × A) × (A × A)) :
    (∃ v ∈ transportedIntersection (fourthLattice L) (fourthShort L r) (fourT Z s),
      s.p • v = pairEquiv A (polarMix s.a s.c u)) ↔
    ∃ w ∈ (L.prod L).prod (L.prod L),
      polarT s.prime.ne_zero s.a s.c Z w ∈
        ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup.prod
          ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup ∧
      polarUnmix s.a s.c (s.p • polarT s.prime.ne_zero s.a s.c Z w) = u := by
  constructor
  · rintro ⟨v, hv, heq⟩
    rw [transportedIntersection_mem] at hv
    let w := (pairEquiv A).symm ((fourT Z s).symm v)
    have hw : pairEquiv A w = (fourT Z s).symm v :=
      (pairEquiv A).apply_symm_apply _
    have hwv : pairEquiv A (polarT s.prime.ne_zero s.a s.c Z w) = v := by
      rw [← fourT_pairEquiv, hw, LinearEquiv.apply_symm_apply]
    refine ⟨w, (pairEquiv_mem_fourthLattice L w).mp ?_,
      (pairEquiv_mem_fourthShort L r _).mp ?_, ?_⟩
    · rw [hw]
      exact hv.1
    · rw [hwv]
      exact hv.2
    · have h : s.p • polarT s.prime.ne_zero s.a s.c Z w = polarMix s.a s.c u := by
        apply (pairEquiv A).injective
        rw [map_nsmul, hwv, heq]
      rw [h, polarUnmix_mix]
  · rintro ⟨w, hw, hs, heq⟩
    refine ⟨fourT Z s (pairEquiv A w), ?_, ?_⟩
    · rw [transportedIntersection_mem, LinearEquiv.symm_apply_apply, fourT_pairEquiv]
      exact ⟨(pairEquiv_mem_fourthLattice L w).mpr hw,
        (pairEquiv_mem_fourthShort L r _).mpr hs⟩
    · rw [fourT_pairEquiv, ← map_nsmul (pairEquiv A), ← heq, polarMix_unmix]

/-- In the mixed integral coordinates the preimage is precisely the subgroup
defined by the congruence modulo the square of the prime. -/
theorem scaled_pair_mem_iff (Z : (A × A) →+ (A × A)) (s : PolarPrime P)
    (L : AddSubgroup A) (r : ℝ) (hZ : ∀ x ∈ L.prod L, Z x ∈ L.prod L)
    (x y : ↥((L.prod L) ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup)) :
    (∃ v ∈ transportedIntersection (fourthLattice L) (fourthShort L r) (fourT Z s),
      s.p • v = pairEquiv A (polarMix s.a s.c (x.val, y.val))) ↔
    (x, y) ∈ intersectionLattice s.p
      (polarInclusion (L.prod L) ((shortSpan L r).prod (shortSpan L r)))
      (polarRestriction Z (L.prod L) ((shortSpan L r).prod (shortSpan L r)) hZ) := by
  rw [scaled_pair_iff_unmix]
  exact polarT_mem_intersectionLattice s.prime.ne_zero s.a s.c Z (L.prod L)
    ((shortSpan L r).prod (shortSpan L r)) hZ x y

/-- The image description also holds for arbitrary ambient vectors. -/
theorem scaled_intersection_image (Z : (A × A) →+ (A × A)) (s : PolarPrime P)
    (L : AddSubgroup A) (r : ℝ) (hZ : ∀ x ∈ L.prod L, Z x ∈ L.prod L)
    (u : Fin 4 → A) :
    (∃ v ∈ transportedIntersection (fourthLattice L) (fourthShort L r) (fourT Z s),
      s.p • v = u) ↔
    ∃ x y : ↥((L.prod L) ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup),
      (x, y) ∈ intersectionLattice s.p
        (polarInclusion (L.prod L) ((shortSpan L r).prod (shortSpan L r)))
        (polarRestriction Z (L.prod L) ((shortSpan L r).prod (shortSpan L r)) hZ) ∧
      pairEquiv A (polarMix s.a s.c (x.val, y.val)) = u := by
  constructor
  · intro hu
    let w := polarUnmix s.a s.c ((pairEquiv A).symm u)
    have hw : pairEquiv A (polarMix s.a s.c w) = u := by
      rw [show w = polarUnmix s.a s.c ((pairEquiv A).symm u) from rfl,
        polarMix_unmix, LinearEquiv.apply_symm_apply]
    have h := (scaled_pair_iff_unmix Z s L r w).mp (by rwa [hw])
    obtain ⟨x, y, hxy, he⟩ := (polarT_intersection_image s.prime.ne_zero s.a s.c Z
      (L.prod L) ((shortSpan L r).prod (shortSpan L r)) hZ w).mp h
    exact ⟨x, y, hxy, by rw [he, hw]⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact (scaled_pair_mem_iff Z s L r hZ x y).mpr hxy

end Q473.PolarBridge
