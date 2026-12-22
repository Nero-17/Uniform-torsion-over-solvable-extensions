import Mathlib

namespace Q473Plus.Effect.FiniteProof
open Polynomial

variable {K : Type*} [Field K]

/-- One division-free cancellation step, reducing p by q. -/
noncomputable def pseudoStep (p q : K[X]) : K[X] :=
  C q.leadingCoeff * p - (C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)) * q

variable {p q : K[X]}

theorem pseudoStep_common {E : Type*} [Field E] (f : K →+* E) (x : E) (hq : q ≠ 0) :
    (eval₂ f x (pseudoStep p q) = 0 ∧ eval₂ f x q = 0) ↔
      (eval₂ f x p = 0 ∧ eval₂ f x q = 0) := by
  have hn : f q.leadingCoeff ≠ 0 := by
    intro he
    exact hq (leadingCoeff_eq_zero.mp (f.injective (he.trans (map_zero f).symm)))
  by_cases h : eval₂ f x q = 0
  · simp [pseudoStep, eval₂_sub, eval₂_mul, h, hn]
  · simp [h]

theorem pseudoStep_leading (p q : K[X]) :
    (C q.leadingCoeff * p).leadingCoeff =
      ((C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)) * q).leadingCoeff := by
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_C_mul_X_pow,
    mul_comm]

theorem pseudoStep_degree (hp : p ≠ 0) (hq : q ≠ 0) (h : q.natDegree ≤ p.natDegree) :
    (pseudoStep p q).degree < p.degree := by
  have hp' : p.leadingCoeff ≠ 0 := fun he => hp (leadingCoeff_eq_zero.mp he)
  have hq' : q.leadingCoeff ≠ 0 := fun he => hq (leadingCoeff_eq_zero.mp he)
  have hl : C q.leadingCoeff * p ≠ 0 := mul_ne_zero (C_ne_zero.mpr hq') hp
  have hm : C p.leadingCoeff * X ^ (p.natDegree - q.natDegree) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hp') (pow_ne_zero _ X_ne_zero)
  have dl : (C q.leadingCoeff * p).degree = p.degree := by
    rw [degree_eq_natDegree hl, natDegree_C_mul hq', degree_eq_natDegree hp]
  have dr : ((C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)) * q).degree =
      p.degree := by
    rw [degree_eq_natDegree (mul_ne_zero hm hq), natDegree_mul hm hq,
      natDegree_C_mul_X_pow _ _ hp', Nat.sub_add_cancel h, degree_eq_natDegree hp]
  exact (degree_sub_lt_left (dl.trans dr.symm) hl (pseudoStep_leading p q)).trans_eq dl

theorem pseudoStep_cancel (hp : p ≠ 0) (hq : q ≠ 0) (h : q.natDegree ≤ p.natDegree) :
    (pseudoStep p q).coeff p.natDegree = 0 :=
  coeff_natDegree_eq_zero_of_degree_lt (pseudoStep_degree hp hq h)

theorem pseudoStep_drop (hp : p ≠ 0) (hq : q ≠ 0) (h : q.natDegree ≤ p.natDegree) :
    pseudoStep p q = 0 ∨ (pseudoStep p q).natDegree < p.natDegree := by
  by_cases hz : pseudoStep p q = 0
  · exact Or.inl hz
  · have hd := pseudoStep_degree hp hq h
    rw [degree_eq_natDegree hz, degree_eq_natDegree hp] at hd
    exact Or.inr (by exact_mod_cast hd)

#print axioms pseudoStep_common
#print axioms pseudoStep_cancel
#print axioms pseudoStep_drop
end Q473Plus.Effect.FiniteProof
