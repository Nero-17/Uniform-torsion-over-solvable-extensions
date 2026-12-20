import Cartier473Hyperplane

namespace Cartier473

variable {R : Type*} [CommRing R]

/-- Compare two equations in the same overlap ring, including a stalk. -/
theorem chartUnitUnique {a b : R}
    (ha : Function.Injective (fun t : R => a * t))
    (heq : Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R)) :
    ∃! u : Rˣ, b = a * (u : R) := by
  have hb : b ∈ Ideal.span ({a} : Set R) := by
    rw [heq]
    exact Ideal.subset_span (Set.mem_singleton b)
  have ha' : a ∈ Ideal.span ({b} : Set R) := by
    rw [← heq]
    exact Ideal.subset_span (Set.mem_singleton a)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hb
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ha'
  have hxy : x * y = 1 := by
    apply ha
    change a * (x * y) = a * 1
    rw [← mul_assoc, ← hx, ← hy, mul_one]
  refine ⟨⟨x, y, hxy, (mul_comm y x).trans hxy⟩, hx, ?_⟩
  intro u hu
  apply Units.ext
  exact ha (hu.symm.trans hx)

/-- On triple overlaps, the direct transition equals the composite. -/
theorem chartUnitCocycle {a b c : R} {u v w : Rˣ}
    (ha : Function.Injective (fun t : R => a * t))
    (hab : b = a * (u : R)) (hbc : c = b * (v : R))
    (hac : c = a * (w : R)) : w = u * v := by
  apply Units.ext
  apply ha
  change a * (w : R) = a * ((u : R) * (v : R))
  rw [← hac, ← mul_assoc, ← hab, ← hbc]

end Cartier473
