import Mathlib

namespace Q473.CE74

theorem reduce_perturbed_units {R k : Type*} [CommRing R] [Field k]
    {m : ℕ} (ρ : R →+* k) (p : R) (hp : ρ p = 0)
    (v : Fin m → R) (B : Fin m → Fin m → Matrix (Fin m) (Fin m) R)
    (i j l : Fin m) :
    ρ (Matrix.mulVec (Matrix.single i j (1 : R) + p • B i j) v l) =
      if l = i then ρ (v j) else 0 := by
  by_cases h : l = i
  · subst l
    simp [Matrix.mulVec, dotProduct, Matrix.single_apply, hp, ite_mul]
  · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, hp, h, Ne.symm h, ite_mul]

end Q473.CE74
