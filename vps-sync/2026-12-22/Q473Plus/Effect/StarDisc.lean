import Q473Plus.Effect.TableDegree

namespace Q473Plus.Effect.RankTables
open CornerTransport Matrix MulOpposite
variable {R : Type*} [Ring R] {k : ℕ}

def regularPair (D : Coordinates (1 : R) k) (s : R →+ R) : R →+ R →+ ℤ :=
  let tr := (oppositeTrace D).comp (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).toAddMonoidHom
  { toFun := fun x => {
      toFun := fun y => tr (x * s y)
      map_zero' := by rw [map_zero,mul_zero,map_zero]
      map_add' := by intro a b; rw [map_add s,mul_add,map_add] }
    map_zero' := by
      ext y
      change tr (0 * s y) = 0
      rw [zero_mul,map_zero]
    map_add' := by
      intro a b
      ext y
      change tr ((a+b) * s y) = tr (a * s y) + tr (b * s y)
      rw [add_mul,map_add] }

theorem regularPair_apply (D : Coordinates (1 : R) k) (s : R →+ R) (x y : R) :
    regularPair D s x y = (D.action (x * s y)).trace := rfl

theorem star_disc (D : Coordinates (1 : R) k) (s : R →+ R) (inv : Function.Involutive s) :
    (Matrix.of fun i j => (D.action (basisElement D i * s (basisElement D j))).trace).det.natAbs =
      (tableTrace (regularCoefficients D)).det.natAbs := by
  let P := Matrix.of fun i j => D.encode (s (basisElement D j)) i
  have expand (j : Fin k) : (∑ i, P i j • basisElement D i) = s (basisElement D j) := by
    change (∑ i, D.encode (s (basisElement D j)) i • basisElement D i) = _
    rw [← basis_sum,D.project,one_mul]
  have square : P * P = 1 := by
    ext i j
    have eq := congrArg (fun x => D.encode (s x) i) (expand j)
    simp only [map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at eq
    have basis : D.encode (basisElement D j) = Pi.single j 1 := D.roundtrip _
    rw [inv,basis] at eq
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact (Finset.sum_congr rfl (fun a _ => mul_comm (P i a) (P a j))).trans
      (eq.trans (by simp [Pi.single_apply]))
  have unit : P.det.natAbs = 1 := by
    have e := congrArg (fun A => (Matrix.det A).natAbs) square
    simp only [Matrix.det_mul,Int.natAbs_mul,Matrix.det_one,Int.natAbs_one] at e
    have pos : 0 < P.det.natAbs := Nat.pos_of_ne_zero (by intro h; simp [h] at e)
    exact Nat.le_antisymm (e ▸ Nat.le_mul_of_pos_right _ pos : P.det.natAbs ≤ 1) pos
  let tr := (oppositeTrace D).comp (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).toAddMonoidHom
  have entry (i j : Fin k) : tableTrace (regularCoefficients D) i j =
      tr (basisElement D i * basisElement D j) := by
    change (D.action (basisElement D i) * D.action (basisElement D j)).trace =
      (D.action (basisElement D i * basisElement D j)).trace
    rw [action_product,Matrix.trace_mul_comm]
  have gram : (Matrix.of fun i j => (D.action (basisElement D i * s (basisElement D j))).trace) =
      tableTrace (regularCoefficients D) * P := by
    ext i j
    change tr (basisElement D i * s (basisElement D j)) = _
    rw [← expand j,Finset.mul_sum,map_sum,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_smul_comm,map_zsmul,smul_eq_mul,entry,mul_comm]
  rw [gram,Matrix.det_mul,Int.natAbs_mul,unit,mul_one]

end Q473Plus.Effect.RankTables
