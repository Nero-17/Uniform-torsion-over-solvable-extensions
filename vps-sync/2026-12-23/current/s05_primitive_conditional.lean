import Mathlib

namespace Q473.CE74.Primitive1349

/-- q presents E/(E ∩ S). The index type of its integral basis is
nonempty, and every basis element has a lift with a unit coordinate. -/
theorem primitive {E V Q I : Type} [AddCommGroup E] [AddCommGroup V]
    [Module ℚ V] [AddCommGroup Q] [FiniteDimensional ℚ V]
    (ι : E →+ V) (spans : Submodule.span ℚ (Set.range ι) = ⊤)
    (S : Submodule ℚ V) (small : Module.finrank ℚ S < Module.finrank ℚ V)
    (q : E →+ Q) (onto : Function.Surjective q)
    (ker : ∀ x, q x = 0 ↔ ι x ∈ S) (b : Module.Basis I ℤ Q) :
    (∀ n : ℤ, n ≠ 0 → ∀ x, ι (n • x) ∈ S → ι x ∈ S) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ y : Q, n • y = 0 → y = 0) ∧
    Nonempty I ∧ ∀ i : I, ∃ z : E, q z = b i ∧ b.repr (q z) i = 1 := by
  have sat : ∀ n : ℤ, n ≠ 0 → ∀ x, ι (n • x) ∈ S → ι x ∈ S := by
    intro n hn x hx
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ] at hx
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    simpa [smul_smul, hn'] using S.smul_mem (n : ℚ)⁻¹ hx
  refine ⟨sat, ?_, ?_, ?_⟩
  · intro n hn y hy
    obtain ⟨x, rfl⟩ := onto y
    apply (ker x).mpr
    apply sat n hn
    exact (ker _).mp (by rw [map_zsmul, hy])
  · by_contra empty
    have all : Set.range ι ⊆ S := by
      rintro _ ⟨x, rfl⟩
      apply (ker x).mp
      apply b.repr.injective
      ext i
      exact (empty ⟨i⟩).elim
    have le := Submodule.span_le.mpr all
    rw [spans] at le
    have eq : S = ⊤ := top_unique le
    rw [eq, finrank_top] at small
    exact lt_irrefl _ small
  · intro i
    obtain ⟨z, hz⟩ := onto (b i)
    exact ⟨z, hz, by simp [hz]⟩

end Q473.CE74.Primitive1349
