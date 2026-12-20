import SearchEffective23CrossRec
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Payload Atlas

structure CrossItem23 (m : ℕ) where
  table : ℕ → ℕ → ℕ → Code
  a : ℕ × ℕ → ℕ → Code
  b : ℕ × ℕ → ℕ → Code
  c : ℕ × ℕ → ℕ → Code
  d : ℕ × ℕ → ℕ → Code
  ha : Primrec₂ a
  hb : Primrec₂ b
  hc : Primrec₂ c
  hd : Primrec₂ d
  ht : Primrec₂ (fun x : ((ℕ × ℕ) × ℕ) × ℕ => fun j => table x.2 j x.1.2)

variable {m n : ℕ} (R : CrossItem23 m)
def CrossItem23.run (x i : ℕ) : Bool :=
  crossRows m R.table (R.a (x,i)) (R.b (x,i)) (R.c (x,i)) (R.d (x,i))

theorem CrossItem23.run_computable : Computable₂ R.run := by
  exact (crossRows_rec23 (table := fun _ => R.table) (n := fun _ => m)
    R.ha R.hb R.hc R.hd R.ht (Primrec.const m)).to_comp

variable {L : Type} [Field L] [Algebra ℚ L] (basis : Module.Basis (Fin m) ℚ L)
  (v : Fin n → L)
def CrossItem23.rep (x i : ℕ) (p q : FractionPair ℚ n) : Prop :=
  (fun k : Fin m => value (R.a (x,i) k.val)) = basis.equivFun (chartExpression v p.1) ∧
  (fun k : Fin m => value (R.b (x,i) k.val)) = basis.equivFun (chartExpression v p.2) ∧
  (fun k : Fin m => value (R.c (x,i) k.val)) = basis.equivFun (chartExpression v q.1) ∧
  (fun k : Fin m => value (R.d (x,i) k.val)) = basis.equivFun (chartExpression v q.2)

theorem CrossItem23.correct
    (ht : ∀ i j : Fin m, (fun k : Fin m => value (R.table i.val j.val k.val)) =
      basis.equivFun (basis i * basis j))
    (test : Formula ℚ (Fin n) → Bool) (hz : ∀ f, test f = true ↔ chartExpression v f = 0)
    (x i : ℕ) (p q : FractionPair ℚ n) (h : R.rep basis v x i p q) :
    R.run x i = fractionTest test p q := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  let T := fun i j k : Fin m => value (R.table i.val j.val k.val)
  rw [← coordinateCross23_correct basis T ht v test hz p q]
  apply Bool.eq_iff_iff.mpr
  rw [CrossItem23.run, crossRows, coordinateCross23, decide_eq_true_eq, decide_eq_true_eq, funext_iff]
  apply forall_congr'
  intro k
  rw [weighted_decode, weighted_decode, ha, hb, hc, hd]

#print axioms CrossItem23.run_computable
#print axioms CrossItem23.correct
end Q473Plus.Effect.FiniteProof.RationalCode
