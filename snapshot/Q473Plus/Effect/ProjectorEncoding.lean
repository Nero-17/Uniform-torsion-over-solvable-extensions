import Q473Plus.Effect.ChartEnumeration
import Q473Plus.Effect.ProjectorTransition
namespace Q473Plus.Effect.Payload
open Atlas LineProjector
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] [Encodable K] [DecidableEq R]
  {n m : ℕ} (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)

def projectorEntry (y : R) : Formula K (Fin n) :=
  (Encodable.decode (α := Formula K (Fin n)) (Nat.find (chartEnum_onto x full y))).getD (.coeff 0)

theorem projectorEntry_eval (y : R) : chartExpression x (projectorEntry x full y) = y :=
  Nat.find_spec (chartEnum_onto x full y)

def projectorEncoding (P : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    Formula K (Fin n) × Formula K (Fin n) :=
  (projectorEntry x full (P i j), projectorEntry x full (P i i))

theorem projectorEncoding_eval (P : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    chartExpression x (projectorEncoding x full P i j).1 = P i j ∧
    chartExpression x (projectorEncoding x full P i j).2 = P i i :=
  ⟨projectorEntry_eval x full _,projectorEntry_eval x full _⟩

theorem projectorEncoding_nonzero (P : Matrix (Fin m) (Fin m) R) (i : surviving P) (j : Fin m) :
    chartExpression x (projectorEncoding x full P i j).2 ≠ 0 := by
  rw [(projectorEncoding_eval x full P i j).2]
  exact (Finset.mem_filter.mp i.property).2
end Q473Plus.Effect.Payload

