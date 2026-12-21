import R12

namespace Q473Plus.Audit.Y12

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem finite_off_initial_union {r : ℕ} (s : Fin r → Γ)
    (hd : Dense (Subgroup.closure (Set.range s) : Set Γ))
    {P : Type*} (D : P → Type*) [∀ i, Group (D i)]
    (specialise : ∀ i, D i →* G)
    (f : P → Γ →* G) (hf : ∀ i, Continuous (f i))
    (closedLoci : ℕ → Set P)
    (exclude : ∀ x : ℕ → P, (∀ j, ∀ n ≥ j, x n ∉ closedLoci j) →
      (∀ b, ∀ n ≥ b, IsOpen ((specialise (x n)).range : Set G) →
        b < (specialise (x n)).range.index) → False) :
    ∃ B : ℕ, (∀ i, (∀ j ≤ B, i ∉ closedLoci j) →
      IsOpen ((specialise i).range : Set G) ∧ (specialise i).range.index ≤ B) ∧
      (Set.range (fun i : {i : P // ∀ j ≤ B, i ∉ closedLoci j} =>
        (specialise i.val).range.comap (f i.val))).Finite := by
  classical
  have bound : ∃ B : ℕ, ∀ i, (∀ j ≤ B, i ∉ closedLoci j) →
      IsOpen ((specialise i).range : Set G) ∧ (specialise i).range.index ≤ B := by
    by_contra h
    have bad : ∀ n : ℕ, ∃ i : P, (∀ j ≤ n, i ∉ closedLoci j) ∧
        (IsOpen ((specialise i).range : Set G) → n < (specialise i).range.index) := by
      intro n
      by_contra hn
      apply h
      refine ⟨n, fun i hi => ?_⟩
      by_contra hi'
      exact hn ⟨i, hi, fun ho => lt_of_not_ge (fun hb => hi' ⟨ho, hb⟩)⟩
    choose x hx using bad
    exact exclude x (fun j n hj => (hx n).1 j hj)
      (fun b n hn ho => lt_of_le_of_lt hn ((hx n).2 ho))
  obtain ⟨B, hB⟩ := bound
  refine ⟨B, hB, ?_⟩
  exact (R12.specialised_comaps s hd
    (P := {i : P // ∀ j ≤ B, i ∉ closedLoci j})
    (fun i => D i.val) (fun i => specialise i.val) (fun i => f i.val)
    (fun i => hf i.val) (fun i => (hB i.val i.property).1) B
    (fun i => (hB i.val i.property).2)).1

end Q473Plus.Audit.Y12
