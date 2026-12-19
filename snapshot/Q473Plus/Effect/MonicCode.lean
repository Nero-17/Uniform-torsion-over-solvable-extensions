import Q473Plus.Effect.GeneratorSearch
namespace Q473Plus.Effect.Payload
open Polynomial

def monicCode (p : List ℚ) : Coeff := p.map rat ++ [rat 1]

theorem monic_nil : decodeCoeff (monicCode []) = 1 := by
  simp [monicCode,decodeCoeff,rat]

theorem monic_cons (a : ℚ) (p : List ℚ) :
    decodeCoeff (monicCode (a :: p)) = C a + X * decodeCoeff (monicCode p) := by
  change C ((a.num:ℚ) / a.den) + X * decodeCoeff (monicCode p) = _
  rw [Rat.num_div_den]

theorem monic_spec (p : List ℚ) :
    (decodeCoeff (monicCode p)).Monic ∧ (decodeCoeff (monicCode p)).natDegree = p.length := by
  induction p with
  | nil => simp [monic_nil]
  | cons a p ih =>
    rw [monic_cons]
    have ne := ih.1.ne_zero
    have lt : (C a).degree < (X * decodeCoeff (monicCode p)).degree := by
      rw [degree_mul,degree_X,degree_eq_natDegree ne]
      exact degree_C_le.trans_lt (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (by exact WithBot.coe_nonneg.mpr (Nat.zero_le _))))
    exact ⟨(monic_X.mul ih.1).add_of_right lt,by
      rw [natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt lt),
        natDegree_mul X_ne_zero ne,natDegree_X,ih.2,List.length_cons,add_comm]⟩

theorem monic_complete (p : Polynomial ℚ) (hp : p.Monic) :
    ∃ l : List ℚ, decodeCoeff (monicCode l) = p := by
  generalize h : p.natDegree = n
  induction n generalizing p with
  | zero => exact ⟨[],monic_nil.trans (hp.natDegree_eq_zero.mp h).symm⟩
  | succ n ih =>
    have deg : p.divX.natDegree = n := by rw [natDegree_divX_eq_natDegree_tsub_one,h];rfl
    have mon : p.divX.Monic := by
      rw [Monic,leadingCoeff,deg,coeff_divX,← h]
      exact hp
    obtain ⟨l,hl⟩ := ih p.divX mon deg
    exact ⟨p.coeff 0 :: l,by rw [monic_cons,hl,add_comm,X_mul_divX_add]⟩
end Q473Plus.Effect.Payload
