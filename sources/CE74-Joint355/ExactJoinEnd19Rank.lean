import Q473Plus.Lie.Multiplicity
namespace Q473Plus.Lie.Nearby
open Matrix

theorem no_cm_block_rank_end19 {I J B L : Type} [Field L] [Fintype J]
    (t s d : B → ℕ) (ht : ∀ i, 0 < t i) (hs : ∀ i, 0 < s i)
    (nonCM : ∀ i, t i = 1 → s i = 1 → False)
    (e : (Σ i, Fin (t i * s i) × Fin (d i)) ≃ I)
    (X : J → Matrix I I L)
    (off : ∀ (i j : B), i ≠ j → ∀ k l a b z, X z (e ⟨i,k,a⟩) (e ⟨j,l,b⟩) = 0)
    (cross : ∀ i (k l : Fin (t i * s i)), k ≠ l → ∀ a b z,
      X z (e ⟨i,k,a⟩) (e ⟨i,l,b⟩) = 0)
    (same : ∀ i (k l : Fin (t i * s i)) a b z,
      X z (e ⟨i,k,a⟩) (e ⟨i,k,b⟩) = X z (e ⟨i,l,a⟩) (e ⟨i,l,b⟩))
    (c : J → L) (u v : I → L)
    (eq : (∑ z, c z • X z) = vecMulVec u v) : vecMulVec u v = 0 := by
  have hm : ∀ i, 2 ≤ t i * s i := by
    intro i
    have h := Nat.mul_pos (ht i) (hs i)
    by_contra bad
    have he : t i * s i = 1 := by omega
    have h₁ := Nat.mul_le_mul_left (t i) (hs i)
    have h₂ := Nat.mul_le_mul_right (s i) (ht i)
    have := ht i
    have hp := hs i
    exact nonCM i (by omega) (by omega)
  have rep := (commonRepeated_of_multiplicity e hm X off cross same).sum c
  rw [eq] at rep
  ext i j
  rcases rep i j with h | ⟨k,l,h,h₁,h₂⟩
  · exact h
  change u k * v l = u i * v j at h
  change u i * v l = 0 at h₁
  change u k * v j = 0 at h₂
  change u i * v j = 0
  rcases mul_eq_zero.mp h₁ with hi | hl
  · rw [hi,zero_mul]
  · rw [← h,hl,mul_zero]

#print axioms no_cm_block_rank_end19
end Q473Plus.Lie.Nearby
