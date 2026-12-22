import Q473Plus.Effect.StdHilbertEquation

namespace Q473Plus.Effect.Atlas.Query
variable {I Ω : Type}

def sparseDen (ts : List (ℚ × (I → ℕ))) : ℕ := (ts.map fun t => t.1.den).prod

def clearSparse (ts : List (ℚ × (I → ℕ))) : List (ℤ × (I → ℕ)) :=
  ts.map fun t => (t.1.num * ((sparseDen ts / t.1.den : ℕ) : ℤ), t.2)

theorem sparseDen_pos (ts : List (ℚ × (I → ℕ))) : 0 < sparseDen ts := by
  induction ts with
  | nil => simp [sparseDen]
  | cons a ts ih =>
    simpa only [sparseDen,List.map_cons,List.prod_cons] using Nat.mul_pos a.1.den_pos ih

theorem clearSparse_spec [Field Ω] [CharZero Ω] [Fintype I]
    (ts : List (ℚ × (I → ℕ))) (y : I → Ω) :
    (ts.map fun t => (t.1 : Ω) * ∏ j, y j ^ t.2 j).sum = 0 ↔
      ((clearSparse ts).map fun t => (t.1 : Ω) * ∏ j, y j ^ t.2 j).sum = 0 := by
  have coef (t : ℚ × (I → ℕ)) (ht : t ∈ ts) :
      ((t.1.num * ((sparseDen ts / t.1.den : ℕ) : ℤ) : ℤ) : Ω) =
        (sparseDen ts : Ω) * (t.1 : Ω) := by
    have dvd : t.1.den ∣ sparseDen ts :=
      List.dvd_prod (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have mul : ((sparseDen ts / t.1.den : ℕ) : Ω) * (t.1.den : Ω) = (sparseDen ts : Ω) := by
      exact_mod_cast Nat.div_mul_cancel dvd
    have nz : (t.1.den : Ω) ≠ 0 := by exact_mod_cast t.1.den_pos.ne'
    rw [Int.cast_mul,Int.cast_natCast,Rat.cast_def,← mul_div_assoc,eq_div_iff nz]
    rw [mul_assoc,mul,mul_comm]
  have total : ((clearSparse ts).map fun t => (t.1 : Ω) * ∏ j, y j ^ t.2 j).sum =
      (sparseDen ts : Ω) * (ts.map fun t => (t.1 : Ω) * ∏ j, y j ^ t.2 j).sum := by
    have scale (l : List Ω) :
        (sparseDen ts : Ω) * l.sum = (l.map fun v => (sparseDen ts : Ω) * v).sum := by
      induction l with
      | nil => simp
      | cons v l ih => simp only [List.sum_cons,List.map_cons,mul_add,ih]
    rw [clearSparse,List.map_map,scale,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply,coef t ht,mul_assoc]
  have nz : (sparseDen ts : Ω) ≠ 0 := by exact_mod_cast (sparseDen_pos ts).ne'
  rw [total,mul_eq_zero]
  simp [nz]

end Q473Plus.Effect.Atlas.Query

