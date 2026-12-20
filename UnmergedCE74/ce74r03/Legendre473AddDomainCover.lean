import Legendre473AddSeparate
import Legendre473AddLocalFormula

namespace Q473.Legendre473
open Q473.Variety.Legendre473

variable {K : Type*} [Field K] [CharZero K]

theorem WeightedPoint.translate_avoid (p : WeightedPoint K)
    (hp : IsCoprime p.a p.b) (z : K) :
    ∃ k : RootOrder K, (p.translate k).b ≠ 0 ∧
      (p.translate k).a / (p.translate k).b ≠ z := by
  have hab : p.a ≠ 0 ∨ p.b ≠ 0 := by
    obtain ⟨u, v, h⟩ := hp
    by_contra! hz
    simp [hz.1, hz.2] at h
  rcases shift_separate p.a p.b z hab with h | h | h
  · exact ⟨⟨0, 1, 3, by norm_num, by norm_num, by norm_num,
      by rw [isUnit_iff_ne_zero]; norm_num⟩, h⟩
  · exact ⟨⟨1, 0, 3, by norm_num, by norm_num, by norm_num,
      by rw [isUnit_iff_ne_zero]; norm_num⟩, h⟩
  · exact ⟨⟨3, 0, 1, by norm_num, by norm_num, by norm_num,
      by rw [isUnit_iff_ne_zero]; norm_num⟩, h⟩

theorem secant_domain_cover (p q : WeightedPoint K)
    (hp : IsCoprime p.a p.b) (hq : IsCoprime q.a q.b) :
    ∃ k l : RootOrder K, Nonempty (SecantDomain (p.translate k) (q.translate l)) := by
  obtain ⟨k, hk, _⟩ := p.translate_avoid hp 0
  obtain ⟨l, hl, hdiff⟩ := q.translate_avoid hq ((p.translate k).a / (p.translate k).b)
  simp only [div_eq_mul_inv] at hdiff
  exact ⟨k, l, ⟨⟨(p.translate k).b⁻¹, (q.translate l).b⁻¹,
    ((q.translate l).a * (q.translate l).b⁻¹ - (p.translate k).a * (p.translate k).b⁻¹)⁻¹,
    mul_inv_cancel₀ hk, mul_inv_cancel₀ hl, mul_inv_cancel₀ (sub_ne_zero.mpr hdiff)⟩⟩⟩

end Q473.Legendre473
