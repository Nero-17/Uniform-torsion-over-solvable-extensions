import CommonSourceTable
import Q473Plus.Effect.ChartTuple

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query

variable {K S T J : Type} [Field K] [Field S] [Field T] [Algebra K S]
  [Algebra K T] [IsAlgClosed T] {n : ℕ}

theorem sectionGlueQuery (A : J → Subalgebra K S) (h t : J → Sˣ)
    (d : ℤ × ℤ) (ι : S →ₐ[K] T) (i : J) (a : ∀ j, A j)
    (overlap : J → Query K (Fin n))
    (left right fi fj : J → Fin n)
    (valid : ∀ j (x : Fin n → T), Query.holds id (overlap j) x →
      x (left j) * x (fi j) = x (right j) * x (fj j))
    (generic : ∀ j, ∃ x : Fin n → T, Query.holds id (overlap j) x ∧
      x (left j) = ι (a j : S) ∧ x (right j) = ι (a i : S) ∧
      x (fi j) = ι (chartFactor h t d i) ∧ x (fj j) = ι (chartFactor h t d j)) :
    ∀ j, ι ((a j : S) * chartFactor h t d i) =
      ι ((a i : S) * chartFactor h t d j) := by
  intro j
  obtain ⟨x, hx, hl, hr, hi, hj⟩ := generic j
  rw [map_mul, map_mul, ← hl, ← hr, ← hi, ← hj]
  exact valid j x hx

#print axioms sectionGlueQuery
end Q473Plus.Effect.Payload
