import Mathlib

namespace Q473.Specialise2117

/-- W packages the extension, root and all coordinates. The same W satisfies
the equations and every bound, including the distinguished inverse. -/
theorem uniform_bounds
    {R B E J X W : Type*} [Fintype R] [Fintype B] [Fintype E] [Fintype J]
    (inv : J) (ord : W → J → ℤ)
    (valid : R → B → E → X → ℕ → Prop)
    (eqns : R → B → E → X → ℕ → W → Prop)
    (cost : R → B → E → J → ℕ)
    (specialise : ∀ r b e x t, valid r b e x t →
      ∃ w, eqns r b e x t w ∧ ∀ j, -(cost r b e j : ℤ) * ((t : ℤ) + 1) ≤ ord w j) :
    ∃ C : ℕ, ∀ r b e x t, valid r b e x t →
      ∃ w, eqns r b e x t w ∧
        -(C : ℤ) * ((t : ℤ) + 1) ≤ ord w inv ∧
        ∀ j, -(C : ℤ) * ((t : ℤ) + 1) ≤ ord w j := by
  classical
  let f : R × B × E × J → ℕ := fun p => cost p.1 p.2.1 p.2.2.1 p.2.2.2
  let C := Finset.univ.sup f
  refine ⟨C, ?_⟩
  intro r b e x t h
  obtain ⟨w, hw, hv⟩ := specialise r b e x t h
  have bound (j : J) : -(C : ℤ) * ((t : ℤ) + 1) ≤ ord w j := by
    have hc : cost r b e j ≤ C :=
      Finset.le_sup (f := f) (Finset.mem_univ (r, b, e, j))
    exact le_trans (mul_le_mul_of_nonneg_right
      (neg_le_neg (Int.ofNat_le.mpr hc)) (by positivity)) (hv j)
  exact ⟨w, hw, bound inv, bound⟩

end Q473.Specialise2117
#print axioms Q473.Specialise2117.uniform_bounds
