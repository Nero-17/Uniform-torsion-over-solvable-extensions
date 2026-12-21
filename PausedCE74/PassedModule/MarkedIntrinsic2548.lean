import MarkedFactor2548
import MarkedLift2548

namespace Q473.Kummer473
theorem markedIntrinsic2548 {R : Type*} [CommRing R] (I : Ideal R)
    (e : R ⧸ I) (he : e * e = e) (n : ℕ) :
    let J := Ideal.comap (Ideal.Quotient.mk I) (Ideal.span {1 - e})
    (∀ a ∈ J ^ n, ∃ b ∈ I ^ n, a - b ∈ J ^ (n + 1)) ∧
    (∀ a ∈ I ^ n, a ∈ J ^ (n + 1) ↔ a ∈ I ^ n * J) := by
  obtain ⟨E, rfl⟩ := Ideal.Quotient.mk_surjective e
  have hmem : E * (1 - E) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_sub, map_one, mul_sub, mul_one, he, sub_self]
  rw [markedFactor2548 I E]
  exact markedLift2548 I E hmem n

theorem markedIndependent2548 {R : Type*} [CommRing R] (I : Ideal R)
    (E F : R) (h : Ideal.Quotient.mk I E = Ideal.Quotient.mk I F) (n : ℕ) :
    (I ⊔ Ideal.span {1 - E}) ^ n = (I ⊔ Ideal.span {1 - F}) ^ n := by
  rw [← markedFactor2548 I E, ← markedFactor2548 I F, h]
end Q473.Kummer473
