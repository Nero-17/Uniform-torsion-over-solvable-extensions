import Q473Plus.Effect.BoxIndependent
namespace Q473Plus.Effect.Payload
variable {K S : Type} [Field K] [Field S] [Algebra K S] {d m : ℕ}

theorem box_regular (A : Subalgebra K S) (z : Fin d → S) (u t : S)
    (hu : u * t^m ∈ A) (hz : ∀ i, u * z i * t^m ∈ A)
    (r : ℕ) (a : Fin d → Fin (r+1)) :
    (u^(d*r) * ∏ i, z i ^ (a i).val) * t^(m*(d*r)) ∈ A := by
  have each (i : Fin d) : (u*t^m)^r * z i ^ (a i).val ∈ A := by
    have h := A.mul_mem (A.pow_mem hu (r-(a i).val)) (A.pow_mem (hz i) (a i).val)
    rw [mul_right_comm u (z i),mul_pow (u*t^m) (z i),← mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (a i).isLt)] at h
    exact h
  have all := A.prod_mem (t := Finset.univ) (f := fun i => (u*t^m)^r * z i ^ (a i).val) (fun i _ => each i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← pow_mul,mul_comm r d,mul_pow,← pow_mul,mul_right_comm] at all
  exact all

theorem box_scaled (z : Fin d → S) (hz : AlgebraicIndependent K z)
    (c : S) (hc : c ≠ 0) (r : ℕ) :
    LinearIndependent K (fun a : Fin d → Fin (r+1) => c * ∏ i, z i ^ (a i).val) := by
  exact (box_independent z hz r).map' (LinearMap.mulLeft K c)
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => mul_left_cancel₀ hc h))
end Q473Plus.Effect.Payload
