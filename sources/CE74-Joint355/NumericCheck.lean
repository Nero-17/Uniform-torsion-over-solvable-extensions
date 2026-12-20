import NumericIdentity
import NumericUniDegree
import NumericUniFormula
import Q473Plus.Effect.ScalarSearch

namespace Q473Plus.Effect.Payload
open Atlas
variable {K : Type} [Field K] [DecidableEq K] {n m : ℕ}
  (c : ℕ → K) (g : Fin m → Formula K (Fin n)) (k : Fin n)

def numericCheck (a : ℕ) : Bool :=
  numericUniTest c a.unpair.1 a.unpair.2.unpair.1 &&
    numericIdentity c g (numericUniFormula c a.unpair.1 k) a.unpair.2.unpair.2

def numericIndex (h : ∃ a, numericCheck c g k a = true) : ℕ :=
  (scalarSearch _ h 0 (Nat.zero_le _)).val.unpair.1

theorem numericCheckHit [CharZero K] (hc : Function.Surjective c)
    (p : Polynomial K) (nz : p ≠ 0)
    (mem : Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin n) K) p ∈
      Ideal.span (Set.range fun j => (g j).poly id)) :
    ∃ a, numericCheck c g k a = true := by
  obtain ⟨a,rfl⟩ := numericUni_surjective hc p
  obtain ⟨b,hb⟩ := numericUni_witness c a nz
  obtain ⟨d,hd⟩ := (numericIdentity_spec c hc g (numericUniFormula c a k)).mpr
    (by rw [numericUniFormula_poly]; exact mem)
  exact ⟨Nat.pair a (Nat.pair b d),by simp only [numericCheck,Nat.unpair_pair,hb,hd,Bool.and_true]⟩

theorem numericIndexSpec (hc : Function.Surjective c)
    (h : ∃ a, numericCheck c g k a = true) :
    numericUni c (numericIndex c g k h) ≠ 0 ∧
    Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin n) K)
      (numericUni c (numericIndex c g k h)) ∈ Ideal.span (Set.range fun j => (g j).poly id) := by
  let a := (scalarSearch _ h 0 (Nat.zero_le _)).val
  have ok : numericCheck c g k a = true := (scalarSearch _ h 0 (Nat.zero_le _)).property
  rw [numericCheck,Bool.and_eq_true] at ok
  have mem := (numericIdentity_spec c hc g (numericUniFormula c a.unpair.1 k)).mp
    ⟨a.unpair.2.unpair.2,ok.2⟩
  rw [numericUniFormula_poly] at mem
  exact ⟨numericUni_nonzero c _ ok.1,mem⟩

end Q473Plus.Effect.Payload
