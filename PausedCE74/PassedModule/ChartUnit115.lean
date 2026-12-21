import Mathlib
namespace Cartier473
variable {R : Type*} [CommRing R]
theorem chartUnit115 (a b : R) (ha : Function.Injective (fun z : R => a * z))
    (h : Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R)) :
    ∃! u : Rˣ, b = a * (u : R) := by
  have hb : b ∈ Ideal.span ({a} : Set R) := by
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hc : a ∈ Ideal.span ({b} : Set R) := by
    rw [← h]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hb
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hc
  have huv : u * v = 1 := by
    apply ha
    change a * (u * v) = a * 1
    rw [← mul_assoc, ← hu, ← hv, mul_one]
  refine ⟨⟨u, v, huv, (mul_comm v u).trans huv⟩, hu, ?_⟩
  intro w hw
  apply Units.ext
  exact ha (hw.symm.trans hu)

theorem chartCocycle115 (a b c : R) (u v w : Rˣ)
    (ha : Function.Injective (fun z : R => a * z))
    (hu : b = a * (u : R)) (hv : c = b * (v : R)) (hw : c = a * (w : R)) :
    u * v = w := by
  apply Units.ext
  apply ha
  change a * ((u : R) * (v : R)) = a * (w : R)
  rw [← mul_assoc, ← hu, ← hv, ← hw]
end Cartier473
