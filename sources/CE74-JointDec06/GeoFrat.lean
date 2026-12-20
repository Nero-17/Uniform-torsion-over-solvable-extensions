import TowerPeriod25Frattini
import TowerPeriod25Small
import TowerPeriod25Generate

namespace Q473Plus.Cad

theorem geoFrat
    {Δ : Type} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)]
    [∀ n, TopologicalSpace (G n)] [∀ n, DiscreteTopology (G n)]
    (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (cont : ∀ n, Continuous (q n))
    (sep : ∀ x y : Δ, (∀ n, q n x = q n y) → x = y)
    (H : Subgroup Δ)
    (phi : ∃ N P : Subgroup Δ, N ≤ H ∧ IsOpen (N : Set Δ) ∧
      P ≤ N ∧ IsOpen (P : Set Δ) ∧
      ∀ M : Subgroup Δ, IsOpen (M : Set Δ) → M < N →
        (∀ L : Subgroup Δ, M ≤ L → L < N → L ≤ M) → P ≤ M) :
    ∃ n, ∀ J : Subgroup Δ, IsClosed (J : Set Δ) →
      J.map (q n) = H.map (q n) → J = H := by
  obtain ⟨N, P, inside, oN, sub, oP, maximal⟩ := phi
  obtain ⟨n, hn⟩ := periodSmall π q compat cont sep (P : Set Δ) oP P.one_mem
  have small : (q n).ker ≤ P := hn
  refine ⟨n, ?_⟩
  intro J closed same
  exact periodFrattiniIntersection (q n) H J N inside (small.trans sub)
    (period25_generate π q compat cont sep N oN n (small.trans sub)
      (fun M oM lt mx => small.trans (maximal M oM lt mx)) J closed) same

end Q473Plus.Cad
