import Mathlib

/-! Integral and rational consequences of a faithful Betti representation. -/

namespace Q473.PolarBridge

variable {S A : Type*} [Ring S] [Ring A] [Algebra ℚ A] {N : ℕ}

/-- A ring representation of a rational algebra is automatically rational linear. -/
noncomputable def bettiLinear (rat : A →+* Matrix (Fin N) (Fin N) ℚ) :
    A →ₗ[ℚ] Matrix (Fin N) (Fin N) ℚ :=
  rat.toRatAlgHom.toLinearMap

@[simp] theorem bettiLinear_apply (rat : A →+* Matrix (Fin N) (Fin N) ℚ) (x : A) :
    bettiLinear rat x = rat x := rfl

theorem bettiAlgebra_finiteDimensional (rat : A →+* Matrix (Fin N) (Fin N) ℚ)
    (hrat : Function.Injective rat) : FiniteDimensional ℚ A :=
  Module.Finite.of_injective (bettiLinear rat) hrat

/-- The entrywise integrality assumption yields an actual embedding of
additive lattices. No basis of the source is required. -/
theorem bettiOrder_embedding (f : S →+* A) (rat : A →+* Matrix (Fin N) (Fin N) ℚ)
    (hf : Function.Injective f) (hrat : Function.Injective rat)
    (hint : ∀ x : S, ∀ i j, ∃ z : ℤ, rat (f x) i j = (z : ℚ)) :
    ∃ e : S →ₗ[ℤ] (Fin N → Fin N → ℤ), Function.Injective e ∧
      ∀ x i j, rat (f x) i j = (e x i j : ℚ) := by
  choose entries hentries using hint
  let g : S →+ (Fin N → Fin N → ℤ) := {
    toFun := entries
    map_zero' := by
      funext i j
      change entries 0 i j = 0
      apply Int.cast_injective (α := ℚ)
      rw [← hentries, map_zero, map_zero, Int.cast_zero] <;> rfl
    map_add' := by
      intro x y
      funext i j
      change entries (x + y) i j = entries x i j + entries y i j
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add, ← hentries, ← hentries, ← hentries, map_add, map_add] <;> rfl }
  refine ⟨g.toIntLinearMap, ?_, hentries⟩
  intro x y hxy
  apply hf
  apply hrat
  ext i j
  rw [hentries, hentries]
  change entries x = entries y at hxy
  rw [hxy]

theorem bettiOrder_finite (f : S →+* A) (rat : A →+* Matrix (Fin N) (Fin N) ℚ)
    (hf : Function.Injective f) (hrat : Function.Injective rat)
    (hint : ∀ x : S, ∀ i j, ∃ z : ℤ, rat (f x) i j = (z : ℚ)) :
    Module.Finite ℤ S := by
  obtain ⟨e, he, _⟩ := bettiOrder_embedding f rat hf hrat hint
  exact Module.Finite.of_injective e he

theorem bettiOrder_free (f : S →+* A) (rat : A →+* Matrix (Fin N) (Fin N) ℚ)
    (hf : Function.Injective f) (hrat : Function.Injective rat)
    (hint : ∀ x : S, ∀ i j, ∃ z : ℤ, rat (f x) i j = (z : ℚ)) :
    Module.Free ℤ S := by
  obtain ⟨e, he, _⟩ := bettiOrder_embedding f rat hf hrat hint
  exact Module.Free.of_equiv (LinearEquiv.ofInjective e he).symm

theorem bettiOrder_rank_le (f : S →+* A) (rat : A →+* Matrix (Fin N) (Fin N) ℚ)
    (hf : Function.Injective f) (hrat : Function.Injective rat)
    (hint : ∀ x : S, ∀ i j, ∃ z : ℤ, rat (f x) i j = (z : ℚ)) :
    Module.finrank ℤ S ≤ N ^ 2 := by
  obtain ⟨e, he, _⟩ := bettiOrder_embedding f rat hf hrat hint
  calc
    Module.finrank ℤ S ≤ Module.finrank ℤ (Fin N → Fin N → ℤ) :=
      LinearMap.finrank_le_finrank_of_injective (f := e) he
    _ = N ^ 2 := by simp [Module.finrank_pi_fintype, pow_two]

end Q473.PolarBridge
