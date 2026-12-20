import TowerPeriod25Compact
import TowerPeriod25Small
import TowerPeriod25Generate

namespace Q473Plus.Cad

theorem period25_open_targets
    {Δ : Type} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    [IsTopologicalGroup Δ]
    {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)]
    [∀ n, TopologicalSpace (G n)] [∀ n, DiscreteTopology (G n)]
    (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (surj : ∀ n, Function.Surjective (q n)) (cont : ∀ n, Continuous (q n))
    (sep : ∀ x y : Δ, (∀ n, q n x = q n y) → x = y)
    (good : ∀ n, Subgroup (G n) → Prop)
    (openPhi : ∀ H : Subgroup Δ, IsClosed (H : Set Δ) → H.index ≠ 0 →
      ∃ N P : Subgroup Δ, N ≤ H ∧ IsOpen (N : Set Δ) ∧ P ≤ N ∧ IsOpen (P : Set Δ) ∧
        ∀ M : Subgroup Δ, IsOpen (M : Set Δ) → M < N →
          (∀ L : Subgroup Δ, M ≤ L → L < N → L ≤ M) → P ≤ M)
    (target : ∀ H : Subgroup Δ, IsClosed (H : Set Δ) → H.index = 0 →
      ∃ n, good n (H.map (q n))) :
    ∃ (C : ℕ) (L : Finset (Σ n, Subgroup (G n))),
      (∀ a ∈ L, good a.1 a.2) ∧
      ∀ J : Subgroup Δ, IsClosed (J : Set Δ) → C < J.index →
        ∃ a ∈ L, J ≤ a.2.comap (q a.1) := by
  refine period25_compact_targets π q compat surj cont sep good ?_ target
  intro H hH hi
  obtain ⟨N,P,hN,oN,hP,oP,h⟩ := openPhi H hH hi
  obtain ⟨n, hn⟩ := periodSmall π q compat cont sep (P : Set Δ) oP P.one_mem
  have le : (q n).ker ≤ P := hn
  exact ⟨N,n,hN,le.trans hP,period25_generate π q compat cont sep N oN n
    (le.trans hP) (fun M oM hM mx => le.trans (h M oM hM mx))⟩

end Q473Plus.Cad
