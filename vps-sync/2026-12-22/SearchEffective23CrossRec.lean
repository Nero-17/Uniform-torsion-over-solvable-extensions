import SearchEffective23FractionCoordinates
import SearchEffective23Table
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Primrec

theorem crossRows_zero23 (n : ℕ) (table : ℕ → ℕ → ℕ → Code)
    (a b c d : ℕ → Code) :
    crossRows n table a b c d =
      vectorZero (fun i => sub (productRow a d table n i) (productRow c b table n i)) n := by
  apply Bool.eq_iff_iff.mpr
  rw [crossRows, decide_eq_true_eq, vectorZero_iff, funext_iff]
  simp only [value_sub, Pi.zero_apply, sub_eq_zero, productRow]

set_option maxHeartbeats 1200000 in
theorem crossRows_rec23 {α : Type} [Primcodable α]
    {a b c d : α → ℕ → Code} {table : α → ℕ → ℕ → ℕ → Code} {n : α → ℕ}
    (ha : Primrec₂ a) (hb : Primrec₂ b) (hc : Primrec₂ c) (hd : Primrec₂ d)
    (ht : Primrec₂ (fun x : (α × ℕ) × ℕ => fun j => table x.1.1 x.2 j x.1.2))
    (hn : Primrec n) :
    Primrec (fun x => crossRows (n x) (table x) (a x) (b x) (c x) (d x)) := by
  have left := (productRow_rec (table := table) ha hd ht hn).1
  have right := (productRow_rec (table := table) hc hb ht hn).1
  have diff : Primrec (fun x : α × ℕ =>
      sub (productRow (a x.1) (d x.1) (table x.1) (n x.1) x.2)
        (productRow (c x.1) (b x.1) (table x.1) (n x.1) x.2)) :=
    sub_rec.comp (left.comp fst snd) (right.comp fst snd)
  simp only [crossRows_zero23]
  exact vectorZero_rec diff.to₂ hn

#print axioms crossRows_rec23
end Q473Plus.Effect.FiniteProof.RationalCode
