import Q473Plus.Effect.CheckedRank
namespace Q473Plus.Effect.Candidate
variable {α : Type*} (dim : α → ℕ × ℕ)

theorem drops_complete {a b : α} (h : Prod.Lex (· < ·) (· < ·) (dim b) (dim a)) :
    drops dim a b = true := by
  unfold drops
  rw [decide_eq_true_eq]
  generalize dim b = x at *
  generalize dim a = y at *
  cases h with
  | left _ _ h => exact Or.inl h
  | right _ h => exact Or.inr ⟨rfl,h⟩

theorem projection_accepts (read : α → ℕ → Candidate α) (verify : α → ℕ → Bool)
    (a : α) (i n : ℕ) (b : Smaller dim a) (f : Fin n → Smaller dim a)
    (code : read a i = .projection n b.val (fun j => (f j).val))
    (good : verify a i = true) : accepts dim read verify a i = true := by
  rw [accepts,good,code,decreases,Bool.and_eq_true_iff,Bool.and_eq_true_iff]
  exact ⟨rfl,drops_complete dim b.property,decide_eq_true (fun j => drops_complete dim (f j).property)⟩
end Q473Plus.Effect.Candidate

