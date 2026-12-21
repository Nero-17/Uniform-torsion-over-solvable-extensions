import Kummer473BranchIndicator2548
namespace Q473.Kummer473
open scoped Classical

theorem indicatorIdeal2548 {R : Type} [CommRing R]
    (x E : R) (mark : Prop)
    (h : Ideal.Quotient.mk (Ideal.span {x}) E = if mark then 1 else 0) :
    Ideal.span {x} ⊔ Ideal.span {1 - E} =
      if mark then Ideal.span {x} else (⊤ : Ideal R) := by
  by_cases hm : mark
  · rw [if_pos hm] at h ⊢
    apply sup_eq_left.mpr
    apply Ideal.span_le.mpr
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_one, h, sub_self]
  · rw [if_neg hm] at h ⊢
    have hx : E ∈ Ideal.span ({x} : Set R) := Ideal.Quotient.eq_zero_iff_mem.mp h
    let J : Ideal R := Ideal.span {x} ⊔ Ideal.span {1 - E}
    have ha : E ∈ J := (show Ideal.span {x} ≤ J from le_sup_left) hx
    have hb : 1 - E ∈ J := (show Ideal.span {1-E} ≤ J from le_sup_right)
      (Ideal.subset_span (Set.mem_singleton _))
    have hone := J.add_mem hb ha
    rw [sub_add_cancel] at hone
    apply top_unique
    intro y _
    simpa only [mul_one] using J.mul_mem_left y hone

theorem indicatorRestriction2548 {R T : Type} [CommRing R] [CommRing T]
    (q : R →+* T) (x E : R) (mark : Prop)
    (h : Ideal.Quotient.mk (Ideal.span {x}) E = if mark then 1 else 0) :
    Ideal.map q (Ideal.span {x} ⊔ Ideal.span {1 - E}) =
      if mark then Ideal.span {q x} else (⊤ : Ideal T) := by
  rw [indicatorIdeal2548 x E mark h]
  by_cases hm : mark
  · rw [if_pos hm, if_pos hm, Ideal.map_span, Set.image_singleton]
  · rw [if_neg hm, if_neg hm, Ideal.map_top]

theorem indicatorOverlap2548 {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (q : R →+* T) (r : S →+* T) (x E : R) (y F : S) (mark : Prop)
    (hE : Ideal.Quotient.mk (Ideal.span {x}) E = if mark then 1 else 0)
    (hF : Ideal.Quotient.mk (Ideal.span {y}) F = if mark then 1 else 0)
    (hxy : Ideal.span ({q x} : Set T) = Ideal.span {r y}) (n : ℕ) :
    Ideal.map q ((Ideal.span {x} ⊔ Ideal.span {1 - E}) ^ n) =
      Ideal.map r ((Ideal.span {y} ⊔ Ideal.span {1 - F}) ^ n) := by
  rw [Ideal.map_pow, Ideal.map_pow, indicatorRestriction2548 q x E mark hE,
    indicatorRestriction2548 r y F mark hF, hxy]

end Q473.Kummer473
