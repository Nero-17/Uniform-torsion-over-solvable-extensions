import TowerPeriod25Actual

namespace Q473Plus.Cad
open Filter

/-- Exclude the entire finite list on one tail, even when the offending
subgroup and its witnessing level vary with the point. -/
theorem periodJoin_eventual_index
    {Δ : Type*} [Group Δ] [TopologicalSpace Δ]
    {G : ℕ → Type} [∀ n, Group (G n)]
    (q : ∀ n, Δ →* G n) (good : ∀ n, Subgroup (G n) → Prop)
    (targets : ∃ (C : ℕ) (L : Finset (Σ n, Subgroup (G n))),
      (∀ a ∈ L, good a.1 a.2) ∧
      ∀ J : Subgroup Δ, IsClosed (J : Set Δ) → C < J.index →
        ∃ a ∈ L, J ≤ a.2.comap (q a.1))
    (J : ℕ → Subgroup Δ) (closed : ∀ i, IsClosed (J i : Set Δ))
    (avoid : ∀ n S, good n S → ∀ᶠ i in atTop, ¬ J i ≤ S.comap (q n)) :
    ∃ C : ℕ, ∀ᶠ i in atTop, (J i).index ≤ C := by
  classical
  obtain ⟨C, L, hg, cover⟩ := targets
  have tail : ∀ᶠ i in atTop, ∀ a ∈ L, ¬ J i ≤ a.2.comap (q a.1) := by
    revert hg
    clear cover
    induction L using Finset.induction_on with
    | empty => intro _; simp
    | @insert a L _ ih =>
      intro hg
      have ha := avoid a.1 a.2 (hg a (Finset.mem_insert_self _ _))
      have hl := ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))
      filter_upwards [ha, hl] with i hi hL b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hi
      · exact hL b hb
  refine ⟨C, tail.mono ?_⟩
  intro i hi
  by_contra! h
  obtain ⟨a, ha, le⟩ := cover (J i) (closed i) h
  exact hi a ha le

end Q473Plus.Cad
