import TowerPeriod25Actual

namespace Q473Plus.Cad

theorem geoActual_targets
    {Δ : Type*} [Group Δ] [TopologicalSpace Δ]
    {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)]
    (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (realize : ∀ x ∈ periodLevels π, ∃ H : Subgroup Δ,
      IsClosed (H : Set Δ) ∧ ∀ n, H.map (q n) = x n)
    (reflect : ∀ H J : Subgroup Δ, IsClosed (H : Set Δ) →
      IsClosed (J : Set Δ) → (∀ n, H.map (q n) = J.map (q n)) → H = J)
    (isolate : ∀ H : Subgroup Δ, IsClosed (H : Set Δ) → H.index ≠ 0 →
      ∃ n, ∀ J : Subgroup Δ, IsClosed (J : Set Δ) → J.map (q n) = H.map (q n) → J = H)
    (volume : ∀ n, Subgroup (G n) → ℝ)
    (dominates : ∀ n, Subgroup (G n) → Prop)
    (positive : ∀ H : Subgroup Δ, IsClosed (H : Set Δ) → H.index = 0 →
      ∀ᶠ n in Filter.atTop, 0 < volume n (H.map (q n)))
    (dom : ∀ H : Subgroup Δ, IsClosed (H : Set Δ) → H.index = 0 →
      ∀ᶠ n in Filter.atTop, dominates n (H.map (q n))) :
    ∃ (C : ℕ) (L : Finset (Σ n, Subgroup (G n))),
      (∀ a ∈ L, 0 < volume a.1 a.2 ∧ dominates a.1 a.2) ∧
      ∀ J : Subgroup Δ, IsClosed (J : Set Δ) → C < J.index →
        ∃ a ∈ L, J ≤ a.2.comap (q a.1) := by
  refine period25_actual_targets π q compat realize reflect
    (fun n S => 0 < volume n S ∧ dominates n S) isolate ?_
  intro H hH hi
  exact ((positive H hH hi).and (dom H hH hi)).exists

end Q473Plus.Cad
