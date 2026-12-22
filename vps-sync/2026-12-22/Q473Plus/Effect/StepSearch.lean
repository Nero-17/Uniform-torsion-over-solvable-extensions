import Q473Plus.Effect.RankComplete

namespace Q473Plus.Effect.Candidate
variable {α : Type*} (dim : α → ℕ × ℕ)
    (read : α → ℕ → Candidate α) (verify : α → ℕ → Bool)

theorem terminal_accepts (a : α) (i d : ℕ)
    (code : read a i = .terminal d) (good : verify a i = true) :
    accepts dim read verify a i = true := by
  simp [accepts, good, code, decreases]

/-- The enumeration may contain invalid codes and multiple certificates for one step.
Only the children at the first n indices of a projection have to decrease. -/
theorem existsCode (geometric : α → Candidate α → Prop)
    (enumerate : ∀ a s, geometric a s → ∃ i, read a i = s)
    (complete : ∀ a i, geometric a (read a i) → verify a i = true)
    (step : ∀ a, (∃ d, geometric a (.terminal d)) ∨
      ∃ (n : ℕ) (b : Smaller dim a) (f : Fin n → Smaller dim a),
        geometric a (.projection n b.val (fun j => (f j).val))) :
    ∀ a, ∃ i, accepts dim read verify a i = true := by
  intro a
  rcases step a with ⟨d, hd⟩ | ⟨n, b, f, hf⟩
  · obtain ⟨i, hi⟩ := enumerate a _ hd
    exact ⟨i, terminal_accepts dim read verify a i d hi (complete a i (hi.symm ▸ hd))⟩
  · obtain ⟨i, hi⟩ := enumerate a _ hf
    exact ⟨i, projection_accepts dim read verify a i n b f hi (complete a i (hi.symm ▸ hf))⟩

end Q473Plus.Effect.Candidate

