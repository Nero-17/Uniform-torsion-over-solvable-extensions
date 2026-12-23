import Mathlib

namespace Q473.Span342

theorem stabilizes {G K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (log : G → V) (H : ℕ → Set G) (hH : Antitone H) :
    ∃ N : ℕ, ∀ h ≥ N,
      Submodule.span K (log '' H h) = Submodule.span K (log '' H N) ∧
      Submodule.span K (log '' H (h + 1)) = Submodule.span K (log '' H N) := by
  classical
  let W := fun h => Submodule.span K (log '' H h)
  let d := fun h => Module.finrank K (W h)
  have hex : ∃ n : ℕ, ∃ i : ℕ, d i = n := ⟨d 0, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have stable (h : ℕ) (hh : N ≤ h) : W h = W N := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_mono (Set.image_mono (hH hh))
    · change d N ≤ d h
      rw [hN]
      exact Nat.find_min' hex ⟨h, rfl⟩
  exact ⟨N, fun h hh => ⟨stable h hh, stable (h + 1) (hh.trans (Nat.le_succ h))⟩⟩

end Q473.Span342
