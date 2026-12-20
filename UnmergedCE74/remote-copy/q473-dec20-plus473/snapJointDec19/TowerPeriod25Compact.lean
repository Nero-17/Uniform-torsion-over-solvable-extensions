import TowerPeriod25Actual
import TowerPeriod25Frattini
import TowerPeriod25Realize
import TowerPeriod25Reflect

namespace Q473Plus.Cad

theorem period25_compact_targets
    {Δ : Type} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)]
    [∀ n, TopologicalSpace (G n)] [∀ n, DiscreteTopology (G n)]
    (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (surj : ∀ n, Function.Surjective (q n)) (cont : ∀ n, Continuous (q n))
    (sep : ∀ x y : Δ, (∀ n, q n x = q n y) → x = y)
    (good : ∀ n, Subgroup (G n) → Prop)
    (frattini : ∀ H : Subgroup Δ, IsClosed (H : Set Δ) → H.index ≠ 0 →
      ∃ (N : Subgroup Δ) (n : ℕ), N ≤ H ∧ (q n).ker ≤ N ∧
        ∀ J : Subgroup Δ, IsClosed (J : Set Δ) →
          N ≤ (J ⊓ N) ⊔ (q n).ker → N ≤ J ⊓ N)
    (target : ∀ H : Subgroup Δ, IsClosed (H : Set Δ) → H.index = 0 →
      ∃ n, good n (H.map (q n))) :
    ∃ (C : ℕ) (L : Finset (Σ n, Subgroup (G n))),
      (∀ a ∈ L, good a.1 a.2) ∧
      ∀ J : Subgroup Δ, IsClosed (J : Set Δ) → C < J.index →
        ∃ a ∈ L, J ≤ a.2.comap (q a.1) := by
  refine period25_actual_targets π q compat
    (periodRealize π q compat surj cont)
    (periodReflectContinuous π q compat cont sep) good ?_ target
  intro H hH hi
  obtain ⟨N,n,hN,small,gen⟩ := frattini H hH hi
  exact ⟨n, fun J hJ => periodFrattiniIntersection (q n) H J N hN small (gen J hJ)⟩

end Q473Plus.Cad
