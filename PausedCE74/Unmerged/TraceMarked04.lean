import TraceUnitBases
import TraceCompose

namespace Q473Plus.Lie.Primes
open Matrix Q473.Rank

/-- The outer-product exclusion required by rank_marked_actual, on the
scalar extension of the algebra spanned by the given matrix units. -/
theorem trace_marked_outer_ce74 {N L : Type} [Fintype N] [DecidableEq N]
    [Field L] (f : ℂ →+* L) {E : Subalgebra ℂ (Matrix N N ℂ)}
    {n : ℕ} {d : Fin n → ℕ} (g : ℕ)
    (e : ∀ i, Fin (d i) → Fin (d i) → Matrix N N ℂ) (m : Fin n → ℕ)
    (hm : ∀ i, 2 ≤ m i ∧ m i ≤ 2*g)
    (mul : ∀ i a b c k, e i a b * e i c k = if b = c then e i a k else 0)
    (orth : ∀ i j, i ≠ j → ∀ a b c k, e i a b * e j c k = 0)
    (total : ∑ i, ∑ a, e i a a = 1)
    (diag : ∀ i a, (e i a a).trace = (m i : ℂ))
    (mem : ∀ i a b, e i a b ∈ E)
    (sp : ∀ x ∈ E, ∃ c : (Σ i, Fin (d i) × Fin (d i)) → ℂ,
      x = ∑ t, c t • e t.1 t.2.1 t.2.2)
    (u v : N → L)
    (hx : vecMulVec u v ∈ Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ)))) :
    vecMulVec u v = 0 := by
  have hb := trace_unit_bases_ce74 E e m (fun i => lt_of_lt_of_le (by decide : 0 < 2)
    (hm i).1) mul orth diag mem sp
  have h := trace_from_orthogonal_units_ce74 f g e m hm mul orth total hb _ hx
  by_contra hn
  apply h
  constructor
  · by_contra! hz
    exact hn (Matrix.ext hz)
  · intro i j k l
    simp only [Matrix.vecMulVec_apply]
    ring

#print axioms trace_marked_outer_ce74
end Q473Plus.Lie.Primes
