import Mathlib

namespace Q473.Descent2138

/-- S is the set of values on the original derived lattice. The order
may include infinity and fractional values. Normalization is imposed
only on scalars, never on the extended ideal. -/
theorem descend {R O Γ : Type*} [CommRing R] [CommRing O] [LinearOrder Γ]
    (ι : R →+* O) (v : R → Γ) (w : O → Γ)
    (normalized : ∀ x, w (ι x) = v x)
    (zero_max : ∀ b, b ≤ w 0)
    (ultra : ∀ x y, min (w x) (w y) ≤ w (x + y))
    (integral : ∀ a x : O, w x ≤ w (a * x))
    (S : Set R) (hS : (0 : R) ∈ S) (z : O) (b : Γ)
    (hz : z ∈ Submodule.span O (ι '' S))
    (hb : w z ≤ b) :
    ∃ x ∈ S, v x ≤ b := by
  by_contra! h
  have hzero : b < w 0 := lt_of_lt_of_le (h 0 hS) (zero_max _)
  apply (not_lt_of_ge hb)
  refine Submodule.span_induction (p := fun x _ => b < w x) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, hx, rfl⟩
    rw [normalized]
    exact h x hx
  · exact hzero
  · intro x y _ _ hx hy
    exact lt_of_lt_of_le (lt_min hx hy) (ultra x y)
  · intro a x _ hx
    exact lt_of_lt_of_le hx (integral a x)

end Q473.Descent2138
#print axioms Q473.Descent2138.descend
