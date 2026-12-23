import Mathlib

namespace Q473.CE74.Coordinates1623

def divide (r D : ℕ) : (Fin r → ℤ) →+ (Fin r → ℚ) where
  toFun z i := (z i : ℚ) / D
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [add_div]

theorem recover {r D : ℕ} (hD : 0 < D)
    (M : AddSubgroup (Fin r → ℚ))
    (hbase : ∀ z : Fin r → ℤ, (fun i => (z i : ℚ)) ∈ M)
    (hbound : ∀ x ∈ M, ∀ i, ∃ a : ℤ, (a : ℚ) = D * x i) :
    (∀ z : Fin r → ℤ, D • z ∈ M.comap (divide r D)) ∧
    (M.comap (divide r D)).map (divide r D) = M := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  constructor
  · intro z
    change divide r D (D • z) ∈ M
    have he : divide r D (D • z) = fun i => (z i : ℚ) := by
      funext i
      change (((D • z) i : ℤ) : ℚ) / D = _
      rw [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      field_simp
    rw [he]
    exact hbase z
  · apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · intro x hx
      choose z hz using hbound x hx
      have he : divide r D z = x := by
        funext i
        change (z i : ℚ) / D = x i
        rw [hz i]
        field_simp
      refine ⟨z, ?_, he⟩
      change divide r D z ∈ M
      rwa [he]

end Q473.CE74.Coordinates1623

