import Q473Plus.Effect.HyperplaneQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {a p q : ℕ}

def chartSupported (one : R) (slot : Fin a → Fin a → Fin p) (pick : Fin q → Fin a) :
    Query R (Fin p) :=
  eachQuery one fun i => .some q (.atom (matrixAll one fun j =>
    .zero (.sub (.var (.inr (slot i j))) (matrixSum one fun t =>
      if j = pick t then .var (.inl t) else .sub (.coeff one) (.coeff one)))))

theorem chartSupported_spec (c : R → k) (one : R) (slot : Fin a → Fin a → Fin p)
    (pick : Fin q → Fin a) (x : Fin p → Ω) :
    holds c (chartSupported one slot pick) x ↔
      ∃ v : Fin a → Fin q → Ω, ∀ i,
        (fun j => x (slot i j)) = ∑ t, v i t • Pi.single (pick t) (1 : Ω) := by
  rw [chartSupported, eachQuery_spec]
  refine Iff.trans (b := ∀ i, ∃ v : Fin q → Ω,
    (fun j => x (slot i j)) = ∑ t, v t • Pi.single (pick t) (1 : Ω)) ?_ ?_
  rotate_left
  ·
    constructor
    · intro h
      choose v hv using h
      exact ⟨v,hv⟩
    · rintro ⟨v,hv⟩ i
      exact ⟨v i,hv i⟩
  apply forall_congr'
  intro i
  rw [holds]
  apply exists_congr
  intro v
  rw [holds, matrixAll_spec, funext_iff]
  apply forall_congr'
  intro j
  rw [Test.holds, Formula.poly, map_sub, sub_eq_zero, matrixSum_spec, Finset.sum_apply]
  simp only [Formula.poly, aeval_X, Sum.elim_inr]
  apply iff_of_eq
  apply congrArg (fun z => x (slot i j) = z)
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : j = pick t <;> simp [h, Formula.poly, Pi.single_apply]

end Q473Plus.Effect.Atlas.Query



