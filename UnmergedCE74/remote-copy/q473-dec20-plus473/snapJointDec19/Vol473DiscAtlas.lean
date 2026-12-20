import Vol473Kummer

namespace Q473Plus.Cad

def Vol473DiscAtlas {C D : Type} (σ : Equiv.Perm D) (e deg : C → ℕ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (B : Set ℂ) (b : ℂ) (π : Y → ℂ)
    (c : Y ≃ {p : (Σ x, Fin (deg x)) × ℂ // p.2 ^ e p.1.1 ∈ B})
    (s : D ≃ {y : Y // π y = b}),
    b ∈ B ∧ b ≠ 0 ∧ Continuous (fun y => (c y).val) ∧
    (∀ y, (c y).val.2 ^ e (c y).val.1.1 = π y) ∧
    ∀ a : D, ∃ g : ℝ → Y, ContinuousOn g (Set.Icc 0 1) ∧
      g 0 = (s a).val ∧ g 1 = (s (σ a)).val ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, π (g t) = Complex.exp (2 * Real.pi * Complex.I * t) * b

theorem Vol473DiscAtlas.data {C D : Type} {σ : Equiv.Perm D}
    {e deg : C → ℕ} [∀ x, NeZero (e x)] (A : Vol473DiscAtlas σ e deg) :
    ∃ (b : ℂ) (d : ∀ x, Fin (deg x) → D) (label : D → Σ x, Fin (deg x))
      (u : D → ℂ) (ζ : C → ℂ),
      (∀ x, IsPrimitiveRoot (ζ x) (e x)) ∧
      Function.Injective (fun a => (label a, u a)) ∧
      (∀ x k, label (d x k) = ⟨x,k⟩) ∧ (∀ x k, u (d x k) ≠ 0) ∧
      (∀ a, label (σ a) = label a) ∧
      (∀ a, u (σ a) = ζ (label a).1 * u a) ∧
      (∀ a, u a ^ e (label a).1 = b) := by
  obtain ⟨Y, τ, B, b, π, c, s, hb, hn, hc, proj, mon⟩ := A
  letI : TopologicalSpace C := ⊥
  letI : DiscreteTopology C := ⟨rfl⟩
  exact ⟨b, transverseKummer σ e deg B b hb hn π c hc proj s mon⟩

end Q473Plus.Cad
