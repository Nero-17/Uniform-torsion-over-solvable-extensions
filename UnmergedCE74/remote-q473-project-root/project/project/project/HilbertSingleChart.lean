import HilbertSingleSymbol
namespace Q473Plus.Effect.Payload.HilbertSingle

variable {K L G A : Type} [Field K] [Field L] [Fintype G] [DecidableEq A]
    (p : G ↪ A)

def chartRow {R : Type} [CommRing R] (z : G → A → R) (i : G) (b : A) : R :=
  if p i = b then 1 else if ∃ j, p j = b then 0 else z i b

theorem chartRow_pivot [DecidableEq G] (z : G → A → K) (i j : G) :
    chartRow p z i (p j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst i
    simp [chartRow]
  · have hn : p i ≠ p j := fun e => h (p.injective e)
    simp [chartRow, hn, h]

theorem chartRow_independent (z : G → A → K) :
    LinearIndependent K (chartRow p z) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have e := congrFun ha (p j)
  simpa [Finset.sum_apply, Pi.smul_apply, chartRow_pivot, smul_eq_mul, mul_ite] using e

theorem chart_specialize {R : Type} [CommRing R] (f : R →+* L) (z : G → A → R)
    (i : G) (b : A) :
    f (chartRow p z i b) = chartRow p (fun j a => f (z j a)) i b := by
  simp [chartRow, apply_ite f]

#print axioms chartRow_independent
end Q473Plus.Effect.Payload.HilbertSingle

