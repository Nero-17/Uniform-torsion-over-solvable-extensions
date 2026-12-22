import SearchEffective23Sum
import SearchEffective23Scalar

namespace Q473Plus.Effect.FiniteProof.RationalCode
open Primrec

def vectorZero (x : ℕ → Code) (n : ℕ) : Bool :=
  isZero (total (fun i => mul (x i) (x i)) n)

theorem vectorZero_iff (x : ℕ → Code) (n : ℕ) :
    vectorZero x n = true ↔ (fun i : Fin n => value (x i.val)) = 0 := by
  rw [vectorZero, isZero_correct, value_total, ← Fin.sum_univ_eq_sum_range]
  simp only [value_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)]
  simp [funext_iff]

variable {α : Type} [Primcodable α]
theorem vectorZero_rec {x : α → ℕ → Code} {n : α → ℕ}
    (hx : Primrec₂ x) (hn : Primrec n) :
    Primrec (fun a => vectorZero (x a) (n a)) := by
  have sq : Primrec (fun a : α × ℕ => mul (x a.1 a.2) (x a.1 a.2)) :=
    mul_rec.comp (hx.comp fst snd) (hx.comp fst snd)
  exact zero_rec.comp (total_rec sq.to₂ hn)

def productRow (x y : ℕ → Code) (table : ℕ → ℕ → ℕ → Code) (n k : ℕ) : Code :=
  weighted x y (fun i j => table i j k) n

set_option maxHeartbeats 900000 in
theorem productRow_rec {x y : α → ℕ → Code} {table : α → ℕ → ℕ → ℕ → Code}
    {n : α → ℕ} (hx : Primrec₂ x) (hy : Primrec₂ y)
    (ht : Primrec₂ (fun a : (α × ℕ) × ℕ => fun j => table a.1.1 a.2 j a.1.2))
    (hn : Primrec n) :
    Primrec₂ (fun a => productRow (x a) (y a) (table a) (n a)) ∧
    Primrec (fun a => vectorZero (productRow (x a) (y a) (table a) (n a)) (n a)) := by
  have row : Primrec (fun a : α × ℕ => productRow (x a.1) (y a.1) (table a.1) (n a.1) a.2) :=
    weighted_rec (α := α × ℕ) (x := fun a => x a.1) (y := fun a => y a.1)
      (table := fun a i j => table a.1 i j a.2) (n := fun a => n a.1)
      (hx.comp (fst.comp fst) snd) (hy.comp (fst.comp fst) snd) ht (hn.comp fst)
  exact ⟨row.to₂, vectorZero_rec row.to₂ hn⟩

theorem productRow_scalar (x y : ℕ → Code) (table : ℕ → ℕ → ℕ → Code)
    (n : ℕ) (unit : Fin n → ℚ) :
    vectorZero (productRow x y table n) n = true ↔
      scalarEval unit (fun i j k => value (table i.val j.val k.val))
        (fun i : Fin 2 => if i = 0 then (fun j => value (x j.val)) else (fun j => value (y j.val)))
        (.mul (.var 0) (.var 1)) = 0 := by
  rw [vectorZero_iff]
  have eq : (fun k : Fin n => value (productRow x y table n k.val)) =
      multiplyCoordinates (fun i j r : Fin n => value (table i.val j.val r.val))
        (fun i => value (x i.val)) (fun j => value (y j.val)) :=
    funext (weighted_decode x y table n)
  rw [eq]
  simp [scalarEval]

#print axioms productRow_rec
#print axioms productRow_scalar
end Q473Plus.Effect.FiniteProof.RationalCode
