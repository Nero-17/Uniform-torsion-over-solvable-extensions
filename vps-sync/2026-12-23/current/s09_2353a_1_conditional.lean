import Mathlib

namespace Q473.CE74.Solvable2353
open IntermediateField
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

def solvableClosure (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] :
    IntermediateField K Ω :=
  sSup {E : IntermediateField K Ω | FiniteDimensional K E ∧ Normal K E ∧
    IsSolvable (E ≃ₐ[K] E)}

theorem contained (F : IntermediateField K Ω)
    (h : ∀ L : IntermediateField K Ω, L ≤ F → FiniteDimensional K L →
      ∃ E : IntermediateField K Ω, L ≤ E ∧ FiniteDimensional K E ∧
        Normal K E ∧ IsSolvable (E ≃ₐ[K] E)) :
    F ≤ solvableClosure K Ω := by
  intro x hx
  have sub : K⟮x⟯ ≤ F := IntermediateField.adjoin_simple_le_iff.mpr hx
  have fin : FiniteDimensional K K⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
  obtain ⟨E, le, hE⟩ := h K⟮x⟯ sub fin
  have inc : E ≤ solvableClosure K Ω := by
    unfold solvableClosure
    exact le_sSup hE
  exact inc (le (IntermediateField.mem_adjoin_simple_self K x))

theorem height_zero : (⊥ : IntermediateField K Ω) ≤ solvableClosure K Ω :=
  bot_le

/-- Equality after scalar extension descends in any projective embedding.
The proportionality scalar descends by taking a nonzero coordinate. -/
theorem descend {F L : Type*} [Field F] [Field L] (ι : F →+* L)
    {I : Type*} (x y : I → F) (i : I) (hi : y i ≠ 0)
    (c : L) (hc : c ≠ 0) (eq : ∀ j, ι (x j) = c * ι (y j)) :
    ∃ a : F, a ≠ 0 ∧ ∀ j, x j = a * y j := by
  have ha : ι (x i / y i) = c := by
    have hn : ι (y i) ≠ 0 := fun h => hi (ι.injective (h.trans (map_zero ι).symm))
    rw [map_div₀, eq i, mul_div_cancel_right₀ _ hn]
  refine ⟨x i / y i, ?_, fun j => ι.injective ?_⟩
  · intro hz
    exact hc (ha.symm.trans (by rw [hz, map_zero]))
  · rw [map_mul, ha, eq j]

theorem points_injective {F L : Type*} [Field F] [Field L] (ι : F →+* L)
    {P Q I : Type*} (base : P → Q) (coords : P → I → F)
    (nz : ∀ p, ∃ i, coords p i ≠ 0)
    (sep : ∀ p q, (∃ a : F, a ≠ 0 ∧ ∀ j, coords p j = a * coords q j) → p = q)
    (compat : ∀ p q, base p = base q →
      ∃ c : L, c ≠ 0 ∧ ∀ j, ι (coords p j) = c * ι (coords q j)) :
    Function.Injective base := by
  intro p q e
  obtain ⟨i, hi⟩ := nz q
  obtain ⟨c, hc, he⟩ := compat p q e
  exact sep p q (descend ι _ _ i hi c hc he)

end Q473.CE74.Solvable2353
