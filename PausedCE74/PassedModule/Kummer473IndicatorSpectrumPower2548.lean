import Kummer473IndicatorUnique2548
namespace Q473.Kummer473
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

private theorem complementLe2548 (I : Ideal T) (e f : T) (h : e-f ∈ I) :
    I ⊔ Ideal.span {1-e} ≤ I ⊔ Ideal.span {1-f} := by
  let J := I ⊔ Ideal.span ({1-f} : Set T)
  refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  have h1 : 1-f ∈ J := (show Ideal.span {1-f} ≤ J from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton _))
  have h2 : e-f ∈ J := (show I ≤ J from le_sup_left) h
  have h3 := J.sub_mem h1 h2
  rw [show 1-f-(e-f) = 1-e by ring] at h3
  exact h3

private theorem mappedIdem2548 (q : R →+* T) (I : Ideal T) (x E : R)
    (hx : Ideal.map q (Ideal.span {x}) = I)
    (hE : E*E-E ∈ Ideal.span ({x} : Set R)) :
    Ideal.Quotient.mk I (q E) * Ideal.Quotient.mk I (q E) = Ideal.Quotient.mk I (q E) := by
  have hm : q (E*E-E) ∈ I := by
    rw [← hx]
    exact Ideal.mem_map_of_mem q hE
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  simp only [map_sub,map_mul] at hz
  exact sub_eq_zero.mp hz

theorem indicatorSpectrumPower2548 (q : R →+* T) (r : S →+* T)
    (I : Ideal T) (x E : R) (y F : S)
    (hx : Ideal.map q (Ideal.span {x}) = I)
    (hy : Ideal.map r (Ideal.span {y}) = I)
    (hE : E*E-E ∈ Ideal.span ({x} : Set R))
    (hF : F*F-F ∈ Ideal.span ({y} : Set S))
    (same : ∀ J : Ideal (T ⧸ I), J.IsPrime →
      (Ideal.Quotient.mk I (q E) ∈ J ↔ Ideal.Quotient.mk I (r F) ∈ J)) (n : ℕ) :
    Ideal.map q ((Ideal.span {x} ⊔ Ideal.span {1-E}) ^ n) =
    Ideal.map r ((Ideal.span {y} ⊔ Ideal.span {1-F}) ^ n) := by
  have he := indicatorUnique2548 _ _ (mappedIdem2548 q I x E hx hE)
    (mappedIdem2548 r I y F hy hF) same
  have hm : q E-r F ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,he,sub_self]
  have hm' : r F-q E ∈ I := by
    rw [← neg_sub]
    exact I.neg_mem hm
  have hid := le_antisymm (complementLe2548 I _ _ hm) (complementLe2548 I _ _ hm')
  rw [Ideal.map_pow, Ideal.map_pow, Ideal.map_sup, Ideal.map_sup, hx, hy,
    Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    map_sub, map_sub, map_one, map_one, hid]

end Q473.Kummer473
