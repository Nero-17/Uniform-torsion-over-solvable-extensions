import Mathlib

namespace Q473.Coeff

open scoped BigOperators

theorem transport {R I J : Type*} [CommRing R] [Fintype I]
    (p : R) (n c : ℕ) (a : I → R)
    (old new : I → Matrix J J R) (X : Matrix J J R)
    (repr : ∑ i, a i • old i = p ^ c • X)
    (close : ∀ i, ∃ E : Matrix J J R, new i = old i + p ^ (n + c) • E) :
    ∃ Y E : Matrix J J R, (∑ i, a i • new i) = p ^ c • Y ∧
      Y = X + p ^ n • E := by
  choose err herr using close
  refine ⟨X + p ^ n • (∑ i, a i • err i), ∑ i, a i • err i, ?_, rfl⟩
  calc
    _ = ∑ i, (a i • old i + p ^ (n + c) • (a i • err i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [herr, smul_add, smul_comm (a i) (p ^ (n + c))]
    _ = _ := by
      rw [Finset.sum_add_distrib, repr, ← Finset.smul_sum, smul_add,
        smul_smul, ← pow_add, Nat.add_comm c n]

end Q473.Coeff
