import Q473Plus.Effect.JacobianSearch
import Q473Plus.Effect.FieldFractionTest
import Q473Plus.Effect.QuotNumerator
import Q473Plus.Effect.MatrixTest
namespace Q473Plus.Effect.Payload
open Atlas
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n k m : ℕ}

namespace SymbolicJacobian

def product (A : Matrix (Fin n) (Fin k) (Formula K (Fin n)))
    (B : Matrix (Fin k) (Fin m) (Formula K (Fin n))) :
    Matrix (Fin n) (Fin m) (Formula K (Fin n)) :=
  Matrix.of fun i j => matrixSum 1 fun u => .mul (A i u) (B u j)

theorem matrixSum_eval (x : Fin n → R) (f : Fin k → Formula K (Fin n)) :
    chartExpression x (matrixSum 1 f) = ∑ i, chartExpression x (f i) := by
  induction k with
  | zero => simp [matrixSum,chartExpression]
  | succ k ih => rw [matrixSum,chartExpression,ih,Fin.sum_univ_succ]; rfl

theorem product_eval (x : Fin n → R) (A : Matrix (Fin n) (Fin k) (Formula K (Fin n)))
    (B : Matrix (Fin k) (Fin m) (Formula K (Fin n))) :
    (product A B).map (chartExpression x) = A.map (chartExpression x) * B.map (chartExpression x) := by
  ext i j
  simp only [product, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply]
  rw [matrixSum_eval]
  simp only [chartExpression]

def candidate [Encodable K] (k n : ℕ) (a : ℕ) :
    Matrix (Fin k) (Fin n) (Formula K (Fin n)) :=
  let u := (Encodable.decode (α := Fin k → Fin n → ℕ) a).getD 0
  Matrix.of fun i j => (Encodable.decode (α := Formula K (Fin n)) (u i j)).getD (.coeff 0)

def check [Encodable K] (A : Matrix (Fin n) (Fin k) (Formula K (Fin n)))
    (test : Formula K (Fin n) → Bool) (a : ℕ) : Bool :=
  let C := product (product A (candidate k n a)) A
  decide (∀ i j, test (.sub (C i j) (A i j)) = true)

theorem check_eq [Encodable K] [DecidableEq R]
    (x : Fin n → R) (E : List (Formula K (Fin n))) (rel : relations x E)
    (test : Formula K (Fin n) → Bool) (correct : IdealTestCorrect E test)
    (A : Matrix (Fin n) (Fin k) (Formula K (Fin n))) (B : Matrix (Fin n) (Fin k) R)
    (ev : A.map (chartExpression x) = B) :
    check A test = fun a => decide (B * (candidate (K := K) k n a).map (chartExpression x) * B = B) := by
  have hz (p) : test p = true ↔ chartExpression x p = 0 := by
    rw [correct, ← rel, RingHom.mem_ker]
    exact (congrArg (· = 0) (expression_aeval x p)).to_iff
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [check,decide_eq_true_eq,hz,chartExpression,sub_eq_zero]
  rw [← Matrix.ext_iff]
  simp only [← ev, ← product_eval, Matrix.map_apply]

theorem scan_eq [Encodable K] [DecidableEq R]
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (B : Matrix (Fin n) (Fin k) R)
    (ok : ∃ X : Matrix (Fin k) (Fin n) R, B * X * B = B)
    (test : ℕ → Bool)
    (eq : test = fun a => decide (B * (candidate (K := K) k n a).map (chartExpression x) * B = B)) :
    ∃ a, test a = true ∧
      ∀ h : ∃ i, test i = true,
        (candidate (K := K) k n (scan test h 0 (Nat.zero_le _)).val).map (chartExpression x) =
          (scanInverse (chartEnum (K := K) x) (chartEnum_onto x full) B ok).val := by
  subst test
  obtain ⟨X,hX⟩ := ok
  choose u hu using fun i j => chartEnum_onto x full (X i j)
  refine ⟨Encodable.encode u,?_,fun _ => rfl⟩
  apply decide_eq_true
  have ex : (candidate (K := K) k n (Encodable.encode u)).map (chartExpression x) = X := by
    ext i j
    simp only [candidate,Encodable.encodek,Option.getD_some,Matrix.map_apply,Matrix.of_apply]
    exact hu i j
  rwa [ex]

end SymbolicJacobian
open SymbolicJacobian

def jacobianCode [DecidableEq R] [Encodable K] [Algebra.Smooth K R]
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin n))) (rel : relations x E)
    (test : Formula K (Fin n) → Bool) (correct : IdealTestCorrect E test) :
    {P : Matrix (Fin n) (Fin n) (Formula K (Fin n)) //
      P.map (chartExpression x) = (jacobianSearch x full E rel).val} := by
  let A := Matrix.of fun i (j : Fin E.length) => formulaPartial i (E.get j)
  let B := Matrix.of fun i (j : Fin E.length) => chartPartial x i (E.get j)
  have ev : A.map (chartExpression x) = B := by
    have he (i : Fin n) (p : Formula K (Fin n)) :
        chartExpression x (formulaPartial i p) = chartPartial x i p := by
      induction p <;> simp_all [formulaPartial,chartExpression,chartPartial,apply_ite]
    ext i j
    exact he i (E.get j)
  have ok : ∃ X : Matrix (Fin E.length) (Fin n) R, B * X * B = B := by
    obtain ⟨P,hv,hr⟩ := formula_presentation x full E rel
    have h := jacobian_exact P
    simp_rw [hv,hr,← chartPartial_eq] at h
    obtain ⟨q,s,r,_⟩ := h
    exact matrix_inner_inverse B q s r
  have existsIndex := scan_eq x full B ok (check A test) (check_eq x E rel test correct A B ev)
  have hit : ∃ i, check A test i = true := existsIndex.imp fun _ h => h.1
  let index := (scan (check A test) hit 0 (Nat.zero_le _)).val
  let C := SymbolicJacobian.product A (candidate E.length n index)
  refine ⟨Matrix.of fun i j => .sub (.coeff (if i = j then 1 else 0)) (C i j), ?_⟩
  have ec : C.map (chartExpression x) = B * (scanInverse (chartEnum (K := K) x)
      (chartEnum_onto x full) B ok).val := by
    obtain ⟨_,_,h⟩ := existsIndex
    rw [show C = SymbolicJacobian.product A (candidate E.length n index) from rfl,product_eval,ev,h hit]
  change _ = 1 - B * (scanInverse (chartEnum (K := K) x) (chartEnum_onto x full) B ok).val
  rw [← ec]
  ext i j
  simp [chartExpression,Matrix.one_apply,apply_ite]

end Q473Plus.Effect.Payload
