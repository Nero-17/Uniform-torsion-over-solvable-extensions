import Mathlib

namespace Q473Plus.Effect
variable {k V I J : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype J]

/-- A fixed independent list in the degree quotient determines every reduction row. -/
theorem hilbertChartUnique (D E : Submodule k V) (same : D = E)
    (pivot : I → V) (standard : J → V)
    (ind : LinearIndependent k (fun j => D.mkQ (standard j)))
    (A B : I → J → k)
    (ha : ∀ i, pivot i - ∑ j, A i j • standard j ∈ D)
    (hb : ∀ i, pivot i - ∑ j, B i j • standard j ∈ E) :
    A = B := by
  subst E
  funext i j
  have h := D.sub_mem (hb i) (ha i)
  rw [sub_sub_sub_cancel_left] at h
  have hq : D.mkQ ((∑ a, A i a • standard a) - ∑ a, B i a • standard a) = 0 :=
    (Submodule.Quotient.mk_eq_zero D).mpr h
  simp only [map_sub,map_sum,map_smul] at hq
  have hz : ∑ a, (A i a - B i a) • D.mkQ (standard a) = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib]
    exact hq
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp ind)
    (fun a => A i a - B i a) hz j)

end Q473Plus.Effect

