import Mathlib

namespace Q473.S17550

variable {K A P : Type*} [Field K] [AddCommGroup A] [Module K A]
  [DecidableEq P]

-- P indexes matrix units across all blocks. rev transposes both indices
-- within a block and m is the multiplicity of that block.
theorem s06_17550_conditional
    (entry : P → A →ₗ[K] K) (unit : P → A) (rev : P → P)
    (m : P → K) (hm : ∀ p, m p ≠ 0)
    (tr : A → A → K)
    (hunit : ∀ p q, entry q (unit p) = if q = p then 1 else 0)
    (htr : ∀ p x, tr x (unit (rev p)) = m p * entry p x)
    {I : Type*} [Fintype I] (b d : I → A)
    (dual : ∀ x, (∑ i, tr (b i) x • d i) = x) :
    ∀ p q, (∑ i, entry p (b i) * entry q (d i)) =
      if q = rev p then (m p)⁻¹ else 0 := by
  intro p q
  have h := congrArg (fun x => entry q x) (dual (unit (rev p)))
  simp only [map_sum, map_smul, smul_eq_mul, htr, hunit, mul_assoc,
    ← Finset.mul_sum] at h
  apply mul_left_cancel₀ (hm p)
  rw [h]
  split <;> simp [hm p]

-- The coordinate tensor is independent of both dual presentations.
theorem independent {I J : Type*} [Fintype I] [Fintype J]
    (entry : P → A →ₗ[K] K) (unit : P → A) (rev : P → P)
    (m : P → K) (hm : ∀ p, m p ≠ 0)
    (tr : A → A → K)
    (hunit : ∀ p q, entry q (unit p) = if q = p then 1 else 0)
    (htr : ∀ p x, tr x (unit (rev p)) = m p * entry p x)
    (b d : I → A) (c e : J → A)
    (hd : ∀ x, (∑ i, tr (b i) x • d i) = x)
    (he : ∀ x, (∑ j, tr (c j) x • e j) = x) :
    (fun p q => ∑ i, entry p (b i) * entry q (d i)) =
    (fun p q => ∑ j, entry p (c j) * entry q (e j)) := by
  funext p q
  exact (s06_17550_conditional entry unit rev m hm tr hunit htr b d hd p q).trans
    (s06_17550_conditional entry unit rev m hm tr hunit htr c e he p q).symm

end Q473.S17550
