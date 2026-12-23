import Mathlib

namespace Q473.Scalar828

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def differences (P : Submodule R M) (G : Set (M → M)) : Submodule R M :=
  Submodule.span R {z | ∃ g ∈ G, ∃ x ∈ P, g x - x = z}

-- The exponential congruence is supplied at the chosen large radius.
theorem scalar_difference (P O F : Submodule R M) (p : R) (r m : ℕ)
    (hPO : P ≤ O) (hF : ∀ y ∈ O, p ^ m • y ∈ F)
    (a : R) (ha : ∃ b : R, a - 1 = p ^ (r + m) * b)
    (x : M) (hx : x ∈ P) :
    (∃ y ∈ P, a • x - x = p ^ (r + m) • y) ∧
    (∃ y ∈ F, a • x - x = p ^ r • y) := by
  obtain ⟨b, hb⟩ := ha
  have hy := P.smul_mem b hx
  have he : a • x - x = p ^ (r + m) • (b • x) := by
    rw [← mul_smul, ← hb, sub_smul, one_smul]
  refine ⟨⟨_, hy, he⟩, ⟨_, hF _ (hPO hy), ?_⟩⟩
  rw [he, pow_add, mul_smul]

theorem unchanged (P O F : Submodule R M) (p : R) (r m : ℕ)
    (hPO : P ≤ O) (hF : ∀ y ∈ O, p ^ m • y ∈ F)
    (G H : Set (M → M)) (hin : G ⊆ H)
    (stable : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P)
    (old : ∀ y ∈ F, p ^ r • y ∈ differences P G)
    (factor : ∀ h ∈ H, ∃ g ∈ G, ∃ a : R,
      (∃ b : R, a - 1 = p ^ (r + m) * b) ∧ ∀ x ∈ P, h x = a • g x) :
    differences P H = differences P G := by
  unfold differences
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨h, hh, x, hx, rfl⟩
    obtain ⟨g, hg, a, ha, he⟩ := factor h hh
    obtain ⟨y, hy, eq⟩ :=
      (scalar_difference P O F p r m hPO hF a ha _ (stable g hg x hx)).2
    have hd : g x - x ∈ differences P G := by
      unfold differences
      exact Submodule.subset_span ⟨g, hg, x, hx, rfl⟩
    rw [he x hx, ← sub_add_sub_cancel (a • g x) (g x) x, eq]
    exact (differences P G).add_mem (old y hy) hd
  · apply Submodule.span_mono
    rintro _ ⟨g, hg, x, hx, rfl⟩
    exact ⟨g, hin hg, x, hx, rfl⟩

end Q473.Scalar828
