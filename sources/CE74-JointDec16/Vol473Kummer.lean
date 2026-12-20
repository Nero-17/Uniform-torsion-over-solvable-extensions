import Vol473Fibre
import Vol473Coordinates

namespace Q473Plus.Cad

theorem transverseKummer {C D Y : Type} [TopologicalSpace Y]
    [TopologicalSpace C] [DiscreteTopology C]
    (σ : Equiv.Perm D) (e deg : C → ℕ) [∀ x, NeZero (e x)]
    (B : Set ℂ) (b : ℂ) (hb : b ∈ B) (hn : b ≠ 0) (π : Y → ℂ)
    (c : Y ≃ {p : (Σ x, Fin (deg x)) × ℂ // p.2 ^ e p.1.1 ∈ B})
    (hc : Continuous (fun y => (c y).val))
    (proj : ∀ y, (c y).val.2 ^ e (c y).val.1.1 = π y)
    (s : D ≃ {y : Y // π y = b})
    (mon : ∀ a : D, ∃ g : ℝ → Y, ContinuousOn g (Set.Icc 0 1) ∧
      g 0 = (s a).val ∧ g 1 = (s (σ a)).val ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, π (g t) = Complex.exp (2 * Real.pi * Complex.I * t) * b) :
    ∃ (d : ∀ x, Fin (deg x) → D) (label : D → Σ x, Fin (deg x))
      (u : D → ℂ) (ζ : C → ℂ),
      (∀ x, IsPrimitiveRoot (ζ x) (e x)) ∧
      Function.Injective (fun a => (label a, u a)) ∧
      (∀ x k, label (d x k) = ⟨x,k⟩) ∧ (∀ x k, u (d x k) ≠ 0) ∧
      (∀ a, label (σ a) = label a) ∧
      (∀ a, u (σ a) = ζ (label a).1 * u a) ∧
      (∀ a, u a ^ e (label a).1 = b) := by
  obtain ⟨chart, lift⟩ := transverseFibre (fun l : Σ x, Fin (deg x) => e l.1)
    B b hb π c hc proj s σ mon
  exact transverseCoordinates σ e deg b hn chart lift

end Q473Plus.Cad
