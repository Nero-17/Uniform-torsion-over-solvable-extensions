import Q473Plus.Effect.LefschetzQuery
import Q473Plus.Effect.MatrixTest

namespace Q473Plus.S08.Span2032
open Q473Plus.Effect.Atlas MvPolynomial

abbrev Slots (N n : ℕ) := ((Fin N × Fin 3) × Fin n) ⊕ Fin n

def spanQuery (N n : ℕ) : Query ℚ (Slots N n) :=
  .some (N * 3) (.atom (matrixAll 1 fun k : Fin n =>
    .zero (.sub
      (matrixSum 1 fun i : Fin N => matrixSum 1 fun j : Fin 3 =>
        .mul (.var (.inl (finProdFinEquiv (i,j)))) (.var (.inr (.inl ((i,j),k)))))
      (.var (.inr (.inr k))))))

variable {N n : ℕ} {K : Type} [Field K] [CharZero K]

def assignment (v : Fin N × Fin 3 → Fin n → K) (x : Fin n → K) : Slots N n → K :=
  Sum.elim (fun t => v t.1 t.2) x

theorem spanQuery_spec (v : Fin N × Fin 3 → Fin n → K) (x : Fin n → K) :
    Query.holds (id : ℚ → ℚ) (spanQuery N n) (assignment v x) ↔
      ∃ c : Fin N × Fin 3 → K, ∀ k : Fin n,
        (∑ i : Fin N, ∑ j : Fin 3, c (i,j) * v (i,j) k) = x k := by
  rw [spanQuery, Query.holds]
  simp only [Query.holds, matrixAll_spec, Test.holds, Formula.poly, map_sub,
    sub_eq_zero, matrixSum_spec, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr,
    assignment]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨fun ij => y (finProdFinEquiv ij), hy⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c (finProdFinEquiv.symm u), ?_⟩
    simpa only [Equiv.symm_apply_apply] using hc

end Q473Plus.S08.Span2032
