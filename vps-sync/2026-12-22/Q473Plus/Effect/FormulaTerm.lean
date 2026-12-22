import Q473Plus.Effect.MatrixTest
import Mathlib.Algebra.MvPolynomial.Funext
namespace Q473Plus.Effect.Atlas
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ}

def formulaPower (one : R) (a : Formula R I) : ℕ → Formula R I
  | 0 => .coeff one
  | m+1 => .mul (formulaPower one a m) a

def formulaProd (one : R) : {m : ℕ} → (Fin m → Formula R I) → Formula R I
  | 0, _ => .coeff one
  | _+1, f => .mul (f 0) (formulaProd one (f ∘ Fin.succ))

theorem formulaPower_eval (c : R → k) (one : R) (hc : c one = 1) (x : I → Ω)
    (a : Formula R I) (m : ℕ) :
    aeval x ((formulaPower one a m).poly c) = (aeval x (a.poly c)) ^ m := by
  induction m with
  | zero => simp [formulaPower,Formula.poly,hc]
  | succ m ih => rw [formulaPower,Formula.poly,map_mul,ih,pow_succ]

theorem formulaProd_eval (c : R → k) (one : R) (hc : c one = 1) (x : I → Ω)
    (a : Fin n → Formula R I) :
    aeval x ((formulaProd one a).poly c) = ∏ i, aeval x ((a i).poly c) := by
  induction n with
  | zero => simp [formulaProd,Formula.poly,hc]
  | succ n ih => rw [formulaProd,Formula.poly,map_mul,ih,Fin.prod_univ_succ];rfl

def formulaTerm (one : R) (j : I) (v : Fin n → I) (s : Fin n →₀ ℕ) : Formula R I :=
  .mul (.var j) (formulaProd one fun i => formulaPower one (.var (v i)) (s i))

theorem formulaTerm_eval (c : R → k) (one : R) (hc : c one = 1) (x : I → Ω)
    (j : I) (v : Fin n → I) (s : Fin n →₀ ℕ) :
    aeval x ((formulaTerm one j v s).poly c) = eval (x ∘ v) (monomial s (x j)) := by
  simp only [formulaTerm,Formula.poly,map_mul,aeval_X,formulaProd_eval c one hc,
    formulaPower_eval c one hc,eval_monomial]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  rfl
end Q473Plus.Effect.Atlas
