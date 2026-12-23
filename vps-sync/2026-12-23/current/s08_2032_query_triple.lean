import Q473Plus.Effect.LefschetzQuery
import Mathlib

namespace Q473.Triple2032
open Q473Plus.Effect.Atlas MvPolynomial
variable {I K : Type} [Field K] [CharZero K] {m n : ℕ}

def total : {m : ℕ} → (Fin m → Formula ℚ I) → Formula ℚ I
  | 0, _ => .coeff 0
  | _+1, p => .add (p 0) (total (p ∘ Fin.succ))

theorem eval_total (p : Fin m → Formula ℚ I) (x : I → K) :
    aeval x ((total p).poly id) = ∑ i, aeval x ((p i).poly id) := by
  induction m with
  | zero => simp [total, Formula.poly]
  | succ m ih =>
    rw [total, Formula.poly, map_add, ih, Fin.sum_univ_succ] <;> rfl

def every : {m : ℕ} → (Fin m → Query ℚ I) → Query ℚ I
  | 0, _ => .atom (.zero (.coeff 0))
  | _+1, p => .both (p 0) (every (p ∘ Fin.succ))

theorem holds_every (p : Fin m → Query ℚ I) (x : I → K) :
    Query.holds id (every p) x ↔ ∀ i, Query.holds id (p i) x := by
  induction m with
  | zero => simp [every, Query.holds, Test.holds, Formula.poly]
  | succ m ih => rw [every, Query.holds, ih, Fin.forall_fin_succ] <;> rfl

abbrev Vars (n : ℕ) := (Fin n × Fin n × Fin n) ⊕ (Fin 3 × Fin n)

def coord (a : Fin 3) (i : Fin n) : Formula ℚ (Vars n) := .var (.inr (a,i))

def bracketPoly (a b : Fin 3) (k : Fin n) : Formula ℚ (Vars n) :=
  total fun i : Fin n => total fun j : Fin n =>
    .mul (.mul (coord a i) (coord b j)) (.var (.inl (i,j,k)))

def triple (n : ℕ) : Query ℚ (Vars n) :=
  .both (every fun k : Fin n => .atom (.zero (.sub (bracketPoly 2 0 k)
    (.mul (.coeff 2) (coord 0 k)))))
    (.both (every fun k : Fin n => .atom (.zero (.sub (bracketPoly 2 1 k)
      (.mul (.coeff (-2)) (coord 1 k)))))
      (every fun k : Fin n => .atom (.zero (.sub (bracketPoly 0 1 k) (coord 2 k)))))

def assign (c : Fin n → Fin n → Fin n → K) (e f h : Fin n → K) : Vars n → K
  | .inl (i,j,k) => c i j k
  | .inr (a,i) => if a = 0 then e i else if a = 1 then f i else h i

def bracketAt (c : Fin n → Fin n → Fin n → K) (u v : Fin n → K) (k : Fin n) : K :=
  ∑ i, ∑ j, u i * v j * c i j k

theorem holds_triple (c : Fin n → Fin n → Fin n → K) (e f h : Fin n → K) :
    Query.holds id (triple n) (assign c e f h) ↔
      (∀ k, bracketAt c h e k = 2 * e k) ∧
      (∀ k, bracketAt c h f k = -2 * f k) ∧
      (∀ k, bracketAt c e f k = h k) := by
  simp only [triple, Query.holds, holds_every, Test.holds, bracketPoly, coord,
    Formula.poly, map_sub, map_mul, eval_total, aeval_X, aeval_C, sub_eq_zero]
  norm_num [assign, bracketAt]

end Q473.Triple2032
#print axioms Q473.Triple2032.holds_triple
