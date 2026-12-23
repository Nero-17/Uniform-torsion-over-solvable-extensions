import Mathlib

noncomputable section
namespace Q473.CE74.InvertTests991
open MvPolynomial

variable {k σ I J : Type*} [Field k] [Fintype J]

def equations (p : I → MvPolynomial σ k) (q : J → MvPolynomial σ k) :
    Option I → MvPolynomial (Option σ) k
  | some i => rename some (p i)
  | none => X none * rename some (∏ j, q j) - 1

variable {K : Type*} [Field K] [Algebra k K]

def project (y : Option σ → K) (i : σ) := y (some i)

theorem read (y : Option σ → K) (f : MvPolynomial σ k) :
    aeval y (rename some f) = aeval (project y) f := by
  have h : (aeval y).comp (rename some) =
      (aeval (project y) : MvPolynomial σ k →ₐ[k] K) := by
    ext i
    simp [project]
  exact DFunLike.congr_fun h f

theorem invert_tests [Fintype I] (p : I → MvPolynomial σ k)
    (q : J → MvPolynomial σ k) (x : σ → K) :
    ((∀ i, aeval x (p i) = 0) ∧ (∀ j, aeval x (q j) ≠ 0)) ↔
      ∃ y : Option σ → K, project y = x ∧
        ∀ i, aeval y (equations p q i) = 0 := by
  constructor
  · rintro ⟨hp, hq⟩
    let d := ∏ j, aeval x (q j)
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hq j
    let y : Option σ → K := fun t => Option.elim t d⁻¹ x
    have hy : project y = x := rfl
    refine ⟨y, hy, ?_⟩
    rintro (_ | i)
    · simp only [equations, map_sub, map_mul, aeval_X, read, hy, map_prod, map_one]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hd)
    · rw [equations, read, hy, hp]
  · rintro ⟨y, hy, h⟩
    constructor
    · intro i
      simpa only [equations, read, hy] using h (some i)
    · have he := h none
      simp only [equations, map_sub, map_mul, aeval_X, read, hy, map_prod, map_one,
        sub_eq_zero] at he
      have hd : (∏ j, aeval x (q j)) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at he
        exact zero_ne_one he
      exact fun j => Finset.prod_ne_zero_iff.mp hd j (Finset.mem_univ j)

end Q473.CE74.InvertTests991
