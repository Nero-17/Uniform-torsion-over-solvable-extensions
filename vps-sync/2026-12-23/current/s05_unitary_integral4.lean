import s05_unitary_conditional

open Matrix

namespace Q473.CE74.Unitary1426

theorem integral4 {R : Type*} [Ring R] (E : Subring R) (p q : ℕ)
    (Q f U : Matrix (Fin 4) (Fin 4) R) (x : Fin 4 → R)
    (hq : ∀ i j, q • Q i j ∈ E) (hf : ∀ i j, f i j ∈ E)
    (hp : ∀ i j, p • U i j ∈ E) (hx : ∀ i, x i ∈ E) :
    ∀ j, (p * q) • (((Q * f * U) *ᵥ x) j) ∈ E := by
  let T := E.matrix (n := Fin 4)
  have hQ : q • Q ∈ T := hq
  have hF : f ∈ T := hf
  have hU : p • U ∈ T := hp
  have hprod := T.mul_mem (T.mul_mem hQ hF) hU
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← mul_smul] at hprod
  have h : ∀ i j, ((p * q) • (Q * f * U)) i j ∈ E := hprod
  intro j
  change ((p * q) • ((Q * f * U) *ᵥ x)) j ∈ E
  rw [← Matrix.smul_mulVec]
  change (∑ k, ((p * q) • (Q * f * U)) j k * x k) ∈ E
  exact E.sum_mem fun k _ => E.mul_mem (h j k) (hx k)

end Q473.CE74.Unitary1426
