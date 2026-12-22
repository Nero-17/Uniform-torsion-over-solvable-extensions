import Mathlib

namespace Q473Plus.Effect.Degree

variable {K : Type} [Field K] (A : Subring K)

def denominatorIdeal (x : K) : Ideal A where
  carrier := {a | (a : K) * x ∈ A}
  zero_mem' := by change (0 : K) * x ∈ A; rw [zero_mul]; exact A.zero_mem
  add_mem' := by
    intro a b ha hb
    change ((a : K) + (b : K)) * x ∈ A
    rw [add_mul]
    exact A.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change ((a : K) * (b : K)) * x ∈ A
    rw [mul_assoc]
    exact A.mul_mem a.property hb

theorem maximal_denominator [IsNoetherianRing A] (x : K) (hx : x ∉ A) :
    ∃ a : A, (a : K) * x ∉ A ∧ (denominatorIdeal A ((a : K) * x)).IsPrime := by
  let D := fun a : A => denominatorIdeal A ((a : K) * x)
  obtain ⟨_,⟨a,ha,rfl⟩,hm⟩ := wellFounded_gt.has_min
    (D '' {a : A | (a : K) * x ∉ A}) ⟨D 1,1,by simpa using hx,rfl⟩
  change (a : K) * x ∉ A at ha
  refine ⟨a,ha,?_,?_⟩
  · intro h
    have h1 : (1 : A) ∈ denominatorIdeal A ((a : K) * x) := by rw [h]; trivial
    change (1 : K) * ((a : K) * x) ∈ A at h1
    exact ha (by simpa using h1)
  · intro b c hbc
    by_cases hb : b ∈ D a
    · exact Or.inl hb
    right
    have hba : ((b * a : A) : K) * x ∉ A := by
      change ((b : K) * (a : K)) * x ∉ A
      rw [mul_assoc]
      exact hb
    have inc : D a ≤ D (b * a) := by
      intro d hd
      change (d : K) * (((b : K) * (a : K)) * x) ∈ A
      rw [mul_assoc, mul_left_comm]
      exact A.mul_mem b.property hd
    have back : D (b * a) ≤ D a := by
      by_contra hn
      exact hm (D (b * a)) ⟨b * a,hba,rfl⟩ (lt_of_le_not_ge inc hn)
    apply back
    change (c : K) * (((b : K) * (a : K)) * x) ∈ A
    rw [mul_assoc, mul_left_comm, ← mul_assoc]
    exact hbc

end Q473Plus.Effect.Degree

