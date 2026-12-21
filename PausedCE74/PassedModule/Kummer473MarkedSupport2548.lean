import Kummer473IndicatorCommonMark2548
namespace Q473.Kummer473
variable {R T : Type} [CommRing R] [CommRing T]

theorem markedSupport2548 (I : Ideal R) (E : R) (hE : E*E-E ∈ I)
    (P : Ideal R) (hP : P.IsPrime) :
    I ⊔ Ideal.span {1-E} ≤ P ↔ I ≤ P ∧ E ∉ P := by
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem]
  constructor
  · rintro ⟨hI,hc⟩
    refine ⟨hI,?_⟩
    intro he
    have h1 := P.add_mem hc he
    rw [sub_add_cancel] at h1
    apply hP.ne_top
    apply top_unique
    intro y _
    simpa only [mul_one] using P.mul_mem_left y h1
  · rintro ⟨hI,he⟩
    refine ⟨hI,?_⟩
    have hm : E*(1-E) ∈ P := by
      rw [show E*(1-E) = -(E*E-E) by ring]
      exact P.neg_mem (hI hE)
    exact (hP.mem_or_mem hm).resolve_left he

theorem originalSupportMark2548 (q : R →+* T) (x E : R)
    (hE : E*E-E ∈ Ideal.span ({x} : Set R))
    (I : Ideal T) (hx : Ideal.map q (Ideal.span {x}) = I)
    (Q : PrimeSpectrum T) (hQ : I ≤ Q.asIdeal) :
    q E ∉ Q.asIdeal ↔
      Ideal.map q (Ideal.span {x} ⊔ Ideal.span {1-E}) ≤ Q.asIdeal := by
  have hle : Ideal.span {x} ≤ Q.asIdeal.comap q :=
    Ideal.map_le_iff_le_comap.mp (hx.le.trans hQ)
  rw [Ideal.map_le_iff_le_comap,
    markedSupport2548 _ E hE _ (Q.isPrime.comap q)]
  exact ⟨fun h => ⟨hle,h⟩, fun h => h.2⟩

end Q473.Kummer473
