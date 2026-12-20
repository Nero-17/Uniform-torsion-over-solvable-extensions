import TowerPeriod25Target

namespace Q473Plus.Cad

/-- Every compatible system is realized simultaneously by a closed subgroup. -/
theorem periodRealize {Δ : Type*} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
    [∀ n, DiscreteTopology (G n)]
    (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (surj : ∀ n, Function.Surjective (q n)) (cont : ∀ n, Continuous (q n))
    (x : ∀ n, Subgroup (G n)) (hx : x ∈ periodLevels π) :
    ∃ H : Subgroup Δ, IsClosed (H : Set Δ) ∧ ∀ n, H.map (q n) = x n := by
  classical
  change ∀ n, (x (n+1)).map (π n) = x n at hx
  let H : Subgroup Δ := ⨅ n, (x n).comap (q n)
  have mem : ∀ g, g ∈ H ↔ ∀ i, q i g ∈ x i := by
    intro g
    simp only [H, Subgroup.mem_iInf, Subgroup.mem_comap]
  have closed : ∀ n, IsClosed {g : Δ | q n g ∈ x n} :=
    fun n => (isClosed_discrete (x n : Set (G n))).preimage (cont n)
  refine ⟨H, ?_, ?_⟩
  · have eq : (H : Set Δ) = ⋂ n, {g : Δ | q n g ∈ x n} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      exact mem g
    rw [eq]
    exact isClosed_iInter closed
  intro n
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact (mem g).mp hg n
  intro a ha
  have lift : ∀ m, n ≤ m → ∃ b ∈ x m, ∀ g, q m g = b → q n g = a := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => exact ⟨a, ha, fun _ h => h⟩
    | succ k _ ih =>
      obtain ⟨b, hb, h⟩ := ih
      rw [← hx k] at hb
      obtain ⟨c, hc, e⟩ := hb
      refine ⟨c, hc, fun g hg => h g ?_⟩
      rw [← compat k g, hg, e]
  have down : Antitone (fun i => {g : Δ | q i g ∈ x i}) := by
    apply antitone_nat_of_succ_le
    intro i g hg
    change q i g ∈ x i
    rw [← hx i]
    exact ⟨q (i+1) g, hg, compat i g⟩
  let F := {g : Δ | q n g = a}
  have compact : IsCompact F :=
    ((isClosed_singleton (x := a)).preimage (cont n)).isCompact
  by_contra bad
  have cover : F ⊆ ⋃ i, {g : Δ | q i g ∈ x i}ᶜ := by
    intro g hg
    by_contra h
    apply bad
    refine ⟨g, (mem g).mpr ?_, hg⟩
    intro i
    by_contra hi
    exact h (Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨s, hs⟩ := compact.elim_finite_subcover
    (fun i => {g : Δ | q i g ∈ x i}ᶜ) (fun i => (closed i).isOpen_compl) cover
  obtain ⟨b, hb, e⟩ := lift (max n (s.sup id)) (le_max_left _ _)
  obtain ⟨g, hg⟩ := surj _ b
  have hf : g ∈ F := e g hg
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hf)
  obtain ⟨his, hn⟩ := Set.mem_iUnion.mp hi
  have le : i ≤ max n (s.sup id) :=
    le_trans (Finset.le_sup (f := id) his) (le_max_right _ _)
  apply hn
  apply down le
  change q _ g ∈ x _
  rw [hg]
  exact hb

end Q473Plus.Cad
