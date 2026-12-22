import SearchRootUMul
import SearchRootCancel
namespace Q473Plus.Effect.FiniteProof.Extend19
open Polynomial
variable {ι K : Type} [Field K]

def divideU (mul : ℕ → ℕ → ℕ) (neg d : ℕ) (q : UCode ι) :
    ℕ → UCode ι → UCode ι
  | 0, p => p
  | n+1, p =>
    if d ≤ n then
      divideU mul neg d q n (p ++ mulU mul q [(n-d,mulEquationCode mul [(neg,[])] (coeffU p n))])
    else p

theorem evalDivideU (c : ℕ → K) (mul : ℕ → ℕ → ℕ) (neg d : ℕ)
    (hm : ∀ a b, c (mul a b) = c a * c b) (hn : c neg = -1)
    (q : UCode ι) (hq : (evalU c q).Monic) (hd : (evalU c q).natDegree = d)
    (n : ℕ) (p : UCode ι) (hp : (evalU c p).degree < ↑n) :
    evalU c (divideU mul neg d q n p) = (evalU c p) %ₘ (evalU c q) := by
  have stop (k : ℕ) (s : UCode ι) (hk : k ≤ d) (hs : (evalU c s).degree < ↑k) :
      evalU c s = (evalU c s) %ₘ (evalU c q) := by
    symm
    apply (modByMonic_eq_self_iff hq).mpr
    rw [degree_eq_natDegree hq.ne_zero,hd]
    exact lt_of_lt_of_le hs (WithBot.coe_le_coe.mpr hk)
  induction n generalizing p with
  | zero => exact stop 0 p (Nat.zero_le _) hp
  | succ n ih =>
    rw [divideU]
    split
    · rename_i h
      have eq : evalU c (p ++ mulU mul q [(n-d,mulEquationCode mul [(neg,[])] (coeffU p n))]) =
          evalU c p - evalU c q * (C ((evalU c p).coeff n) * X ^ (n-d)) := by
        rw [evalU_append,evalU_mulU c mul hm]
        simp [evalU,decodeProduct c mul hm,decodeCoeffU,decodeEquation,hn,sub_eq_add_neg,
          neg_mul,mul_neg]
        <;> ring
      rw [ih _ (by rw [eq]; exact degree_cancel_top _ _ hq hd h hp),eq]
      apply modByMonic_eq_of_dvd_sub hq
      rw [sub_right_comm,sub_self,zero_sub]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    · exact stop (n+1) p (by omega) hp

#print axioms evalDivideU
end Q473Plus.Effect.FiniteProof.Extend19
