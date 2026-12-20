import TowerPeriod25Target

namespace Q473Plus.Cad

theorem period25_actual_targets
    {Δ : Type*} [Group Δ] [TopologicalSpace Δ]
    {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)]
    (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (realize : ∀ x ∈ periodLevels π, ∃ H : Subgroup Δ,
      IsClosed (H : Set Δ) ∧ ∀ n, H.map (q n) = x n)
    (reflect : ∀ H J : Subgroup Δ, IsClosed (H : Set Δ) →
      IsClosed (J : Set Δ) → (∀ n, H.map (q n) = J.map (q n)) → H = J)
    (good : ∀ n, Subgroup (G n) → Prop)
    (isolate : ∀ H : Subgroup Δ, IsClosed (H : Set Δ) → H.index ≠ 0 →
      ∃ n, ∀ J : Subgroup Δ, IsClosed (J : Set Δ) → J.map (q n) = H.map (q n) → J = H)
    (target : ∀ H : Subgroup Δ, IsClosed (H : Set Δ) → H.index = 0 →
      ∃ n, good n (H.map (q n))) :
    ∃ (C : ℕ) (L : Finset (Σ n, Subgroup (G n))),
      (∀ a ∈ L, good a.1 a.2) ∧
      ∀ J : Subgroup Δ, IsClosed (J : Set Δ) → C < J.index →
        ∃ a ∈ L, J ≤ a.2.comap (q a.1) := by
  classical
  choose H hc hm using realize
  let idx := fun x => if h : x ∈ periodLevels π then (H x h).index else 0
  have iso : ∀ x ∈ periodLevels π, idx x ≠ 0 →
      ∃ n, ∀ y ∈ periodLevels π, y n = x n → y = x := by
    intro x hx hi
    obtain ⟨n, hn⟩ := isolate (H x hx) (hc x hx) (by simpa [idx, hx] using hi)
    refine ⟨n, ?_⟩
    intro y hy he
    have hh := hn (H y hy) (hc y hy) (by rw [hm y hy, hm x hx, he])
    funext i
    rw [← hm y hy i, ← hm x hx i, hh]
  have tgt : ∀ x ∈ periodLevels π, idx x = 0 → ∃ n, good n (x n) := by
    intro x hx hi
    obtain ⟨n, hn⟩ := target (H x hx) (hc x hx) (by simpa [idx, hx] using hi)
    exact ⟨n, by rwa [hm x hx] at hn⟩
  obtain ⟨C,L,hL,hlarge⟩ := periodFiniteTargets π idx good iso tgt
  refine ⟨C,L,hL,?_⟩
  intro J hJ hi
  let x := fun n => J.map (q n)
  have hx : x ∈ periodLevels π := by
    intro n
    change (J.map (q (n+1))).map (π n) = J.map (q n)
    have e : (π n).comp (q (n+1)) = q n := MonoidHom.ext (compat n)
    rw [Subgroup.map_map, e]
  have eq := reflect (H x hx) J (hc x hx) hJ (hm x hx)
  obtain ⟨a, ha, hs⟩ := hlarge x hx (by simpa [idx, hx, eq] using hi)
  exact ⟨a,ha,Subgroup.map_le_iff_le_comap.mp hs⟩

end Q473Plus.Cad
