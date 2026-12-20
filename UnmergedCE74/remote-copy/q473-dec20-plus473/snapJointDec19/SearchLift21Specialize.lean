import SearchLift21Monic

namespace Q473Plus.Effect.FiniteProof.Lift19

private theorem clear21 {R S T : Type} [CommRing R] [CommRing S] [Field T]
    (f : S →+* T) (j : R →+* S) (P : Polynomial R) (A B : S)
    (x : T) (hx : x * f B = f A) :
    (P.map (f.comp j)).eval x * f B ^ P.natDegree =
      f (∑ n ∈ Finset.range (P.natDegree + 1),
        j (P.coeff n) * A ^ n * B ^ (P.natDegree - n)) := by
  have deg : (P.map (f.comp j)).natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le deg), Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  rw [Polynomial.coeff_map, RingHom.comp_apply, map_mul, map_mul, map_pow, map_pow,
    ← hx, mul_pow, mul_assoc (f (j (P.coeff n))) (x ^ n) (f B ^ P.natDegree)]
  rw [mul_assoc (f (j (P.coeff n))) (x ^ n * f B ^ n),
    mul_assoc (x ^ n), ← pow_add, Nat.add_sub_of_le le]

theorem specialize21 {R S L Ω : Type} [CommRing R] [CommRing S] [Field L] [Field Ω]
    (i : S →+* L) (hi : Function.Injective i) (v : S →+* Ω) (j : R →+* S)
    (P : Polynomial R) (A B : S) (z : L) (rel : z * i B = i A)
    (root : (P.map (i.comp j)).eval z = 0) (nz : v B ≠ 0) :
    (P.map (v.comp j)).eval (v A / v B) = 0 := by
  refine (mul_eq_zero.mp (show (P.map (v.comp j)).eval (v A / v B) * v B ^ P.natDegree = 0 from
    ?_)).resolve_right (pow_ne_zero _ nz)
  rw [clear21 v j P A B _ (div_mul_cancel₀ _ nz)]
  refine (congrArg v ?_).trans (map_zero v)
  apply hi
  rw [← clear21 i j P A B z rel, root, zero_mul, map_zero]

#print axioms specialize21
end Q473Plus.Effect.FiniteProof.Lift19
