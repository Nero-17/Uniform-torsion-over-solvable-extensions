import Mathlib
namespace Cartier473
variable {R : Type*} [CommRing R]

theorem overlapUnit146 {a b : R} (h : Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R))
    (reg : Function.Injective (fun x : R => a * x)) :
    ∃! u : Rˣ, a = (u : R) * b := by
  have ha : a ∈ Ideal.span ({b} : Set R) := by
    rw [← h]
    exact Ideal.subset_span (by simp)
  have hb : b ∈ Ideal.span ({a} : Set R) := by
    rw [h]
    exact Ideal.subset_span (by simp)
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hb
  have huv : u * v = 1 := by
    apply reg
    change a * (u * v) = a * 1
    rw [mul_comm u v, ← mul_assoc, ← hv, ← hu, mul_one]
  refine ⟨⟨u,v,huv,(mul_comm v u).trans huv⟩, hu.trans (mul_comm _ _), ?_⟩
  intro w hw
  apply Units.ext
  change (w : R) = u
  apply reg
  change a * (w : R) = a * u
  calc
    a * (w : R) = b * u * (w : R) := by rw [← hu]
    _ = (↑w * b) * u := by ring
    _ = a * u := by rw [← hw]

theorem tripleUnit146 (K : Ideal R) {a b c u v : R}
    (h : a - u * b ∈ K) (g : b - v * c ∈ K) : a - u * v * c ∈ K := by
  rw [show a - u * v * c = (a - u * b) + u * (b - v * c) by ring]
  exact K.add_mem h (K.mul_mem_left u g)

theorem reverseUnit146 (K : Ideal R) (u : Rˣ) {a b : R} :
    (↑u * a - b ∈ K) ↔ (a - ↑(u⁻¹) * b ∈ K) := by
  constructor
  · intro h
    have hm := K.mul_mem_left (↑(u⁻¹) : R) h
    rw [mul_sub, ← mul_assoc, show (↑(u⁻¹) : R) * ↑u = 1 from u.inv_val, one_mul] at hm
    exact hm
  · intro h
    have hm := K.mul_mem_left (↑u : R) h
    rw [mul_sub, ← mul_assoc, show (↑u : R) * ↑(u⁻¹) = 1 from u.val_inv, one_mul] at hm
    exact hm
end Cartier473
