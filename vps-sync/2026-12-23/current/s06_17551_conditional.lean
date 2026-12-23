import Mathlib

open Polynomial
namespace Q473.CE74

theorem s06_17551_conditional
    {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B]
    {I : Type*} {D : I → I → Type*} [∀ i j, Ring (D i j)]
    (ext : A →+* B) (faithful : Function.Injective ext)
    (block : ∀ i j, B →+* D i j)
    (separate : ∀ b : B, (∀ i j, block i j b = 0) → b = 0)
    (g : ℕ) (S : A)
    (off : ∀ i j, i ≠ j → block i j (ext S) = 0)
    (diag : ∀ i, ∃ m : ℕ, 2 ≤ m ∧ m ≤ 2 * g ∧
      ∃ swap : D i i, swap ^ 2 = 1 ∧ (m : D i i) * block i i (ext S) = swap) :
    aeval S (X * ∏ m ∈ Finset.Icc 2 (2 * g),
      (((m : K[X]) * X) ^ 2 - 1)) = 0 := by
  apply faithful
  rw [map_zero]
  apply separate
  intro i j
  let φ : K[X] →+* D i j :=
    (block i j).comp (ext.comp (aeval S).toRingHom)
  have hx : φ X = block i j (ext S) := by
    simp [φ]
  change φ _ = 0
  rw [map_mul]
  by_cases h : i = j
  · subst j
    obtain ⟨m, hlo, hhi, swap, hs, hm⟩ := diag i
    have mem : m ∈ Finset.Icc 2 (2 * g) := Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem
      (fun n : ℕ => ((n : K[X]) * X) ^ 2 - 1) mem
    rw [hq, map_mul, map_sub, map_pow, map_mul, map_natCast, hx, hm, hs,
      map_one, sub_self, zero_mul, mul_zero]
  · rw [hx, off i j h, zero_mul]

end Q473.CE74
