import SearchEffective23Rational
namespace Q473Plus.Effect.FiniteProof.RationalCode

def encodeRat (q : ℚ) : Code :=
  ((q.num.toNat, (-q.num).toNat), q.den - 1)

theorem value_encodeRat (q : ℚ) : value (encodeRat q) = q := by
  have hn : (q.num.toNat : ℤ) - ((-q.num).toNat : ℤ) = q.num := by omega
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  have num : (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast hn
  have den : ((q.den - 1 : ℕ) : ℚ) + 1 = (q.den : ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : ℚ)) hd
  simp only [value, encodeRat, num, den]
  exact Rat.num_div_den q

#print axioms value_encodeRat
end Q473Plus.Effect.FiniteProof.RationalCode
