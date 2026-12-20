import Cartier473Hyperplane

namespace Cartier473

variable {R : Type*} [CommRing R]

/-- On an overlap the regular generator fixes a unique transition unit.
The induced transition on the power ideal is its corresponding power. -/
theorem chart_bundle_transition (a b : R) (N : ℕ)
    (ha : Function.Injective (fun t : R => a * t))
    (same : Ideal.span {a} = Ideal.span {b}) :
    ∃! u : Rˣ, b = a * (u : R) ∧
      b ^ (2 * N) = a ^ (2 * N) * ((u ^ (2 * N) : Rˣ) : R) := by
  have hb : b ∈ Ideal.span {a} := by
    rw [same]
    exact Ideal.subset_span (Set.mem_singleton b)
  have hmem : a ∈ Ideal.span {b} := by
    rw [← same]
    exact Ideal.subset_span (Set.mem_singleton a)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hb
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
  have hxy : x * y = 1 := by
    apply ha
    change a * (x * y) = a * 1
    rw [← mul_assoc, ← hx, ← hy, mul_one]
  let u : Rˣ := ⟨x, y, hxy, (mul_comm y x).trans hxy⟩
  have hu : b = a * (u : R) := hx
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · simp [hu, mul_pow]
  · intro v hv
    exact Units.ext (ha (hv.1.symm.trans hu))

end Cartier473
