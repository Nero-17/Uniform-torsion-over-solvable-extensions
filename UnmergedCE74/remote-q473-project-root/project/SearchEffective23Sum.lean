import SearchEffective23Rational
import SearchEffective23Field

namespace Q473Plus.Effect.FiniteProof.RationalCode

def total (f : ℕ → Code) (n : ℕ) : Code :=
  Nat.rec (motive := fun _ => Code) ((0,0),0) (fun i t => add t (f i)) n

theorem value_total (f : ℕ → Code) (n : ℕ) :
    value (total f n) = ∑ i ∈ Finset.range n, value (f i) := by
  induction n with
  | zero => simp [total, value]
  | succ n ih =>
    change value (add (total f n) (f n)) = _
    rw [value_add, ih, Finset.sum_range_succ]

open Primrec
variable {α : Type} [Primcodable α]

theorem total_rec {f : α → ℕ → Code} {n : α → ℕ}
    (hf : Primrec₂ f) (hn : Primrec n) :
    Primrec (fun a => total (f a) (n a)) :=
  Primrec.nat_rec' (h := fun a t => add t.2 (f a t.1))
    hn (Primrec.const ((0,0),0))
    (add_rec.comp (snd.comp snd) (hf.comp fst (fst.comp snd)))

def weighted (x y : ℕ → Code) (table : ℕ → ℕ → Code) (n : ℕ) : Code :=
  total (fun i => total (fun j => mul (mul (x i) (y j)) (table i j)) n) n

set_option maxHeartbeats 900000 in
theorem weighted_rec {x y : α → ℕ → Code} {table : α → ℕ → ℕ → Code}
    {n : α → ℕ} (hx : Primrec₂ x) (hy : Primrec₂ y)
    (ht : Primrec₂ (fun a : α × ℕ => table a.1 a.2)) (hn : Primrec n) :
    Primrec (fun a => weighted (x a) (y a) (table a) (n a)) := by
  have prod : Primrec (fun a : (α × ℕ) × ℕ => mul (x a.1.1 a.1.2) (y a.1.1 a.2)) :=
    mul_rec.comp (hx.comp (fst.comp fst) (snd.comp fst)) (hy.comp (fst.comp fst) snd)
  have step : Primrec (fun a : (α × ℕ) × ℕ =>
      mul (mul (x a.1.1 a.1.2) (y a.1.1 a.2)) (table a.1.1 a.1.2 a.2)) :=
    mul_rec.comp prod (ht.comp fst snd)
  have inner : Primrec (fun a : α × ℕ => total
      (fun j => mul (mul (x a.1 a.2) (y a.1 j)) (table a.1 a.2 j)) (n a.1)) :=
    total_rec (α := α × ℕ) (n := fun a => n a.1) step.to₂ (hn.comp fst)
  exact total_rec (α := α) (n := n) inner.to₂ hn

theorem weighted_decode (x y : ℕ → Code) (table : ℕ → ℕ → ℕ → Code)
    (n : ℕ) (k : Fin n) :
    value (weighted x y (fun i j => table i j k.val) n) =
      multiplyCoordinates (fun i j r : Fin n => value (table i.val j.val r.val))
        (fun i => value (x i.val)) (fun j => value (y j.val)) k := by
  unfold weighted multiplyCoordinates
  simp only [value_total, value_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]

#print axioms weighted_rec
#print axioms weighted_decode
end Q473Plus.Effect.FiniteProof.RationalCode
