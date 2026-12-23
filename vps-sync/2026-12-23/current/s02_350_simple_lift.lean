import Mathlib

namespace Q473.SimpleLift350

variable {K W G ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Group G]
    (ρ : G →* (W ≃ₗ[K] W)) (N : Subgroup G)

abbrev Stable := {V : Submodule K W // ∀ n ∈ N, ∀ x ∈ V, ρ n x ∈ V}

/-- Select the supplied complete lattice order even on a subtype with a
pre-existing order instance. -/
abbrev latticeLE {L : Type*} [CompleteLattice L] (x y : L) : Prop := x ≤ y

private theorem topCriterion {L : Type*} [CompleteLattice L] (x : L)
    (h : ⊤ ≤ x) : x = ⊤ := top_unique h

private theorem botCriterion {L : Type*} [CompleteLattice L] (x : L)
    (h : x ≤ ⊥) : x = ⊥ := bot_unique h

private theorem rangeBound {L J : Type*} [CompleteLattice L] (f : J → L) (j : J) :
    f j ≤ sSup (Set.range f) := le_sSup ⟨j, rfl⟩

theorem simple_lift [CompleteLattice (Stable ρ N)]
    (ord : ∀ a b : Stable ρ N, latticeLE a b ↔ a.val ≤ b.val)
    (t : G → Stable ρ N ≃o Stable ρ N)
    (fixed_iff : ∀ V : Stable ρ N, (∀ g, t g V = V) ↔
      ∀ g, ∀ x ∈ V.val, ρ g x ∈ V.val)
    (U : ι → Submodule K W)
    (span : (⨆ i, U i) = ⊤)
    (stable : ∀ i g, ∀ x ∈ U i, ρ g x ∈ U i)
    (irr : ∀ i, ∀ V : Submodule K W, V ≤ U i → V ≠ ⊥ →
      (∀ g, ∀ x ∈ V, ρ g x ∈ V) → V = U i) :
    ∃ S : Set (Stable ρ N), sSup S = ⊤ ∧
      (∀ a ∈ S, ∀ g, t g a = a) ∧
      (∀ a ∈ S, ∀ b : Stable ρ N, latticeLE b a → b ≠ ⊥ →
        (∀ g, t g b = b) → b = a) := by
  let lift : ι → Stable ρ N := fun i =>
    ⟨U i, fun n _ => stable i n⟩
  refine ⟨Set.range lift, ?_, ?_, ?_⟩
  · refine topCriterion (sSup (Set.range lift)) ?_
    refine (ord ⊤ (sSup (Set.range lift))).2 ?_
    have h : (⨆ i, U i) ≤ (sSup (Set.range lift)).val := by
      apply iSup_le
      intro i
      exact (ord (lift i) (sSup (Set.range lift))).1 (rangeBound lift i)
    rw [span] at h
    exact le_top.trans h
  · rintro _ ⟨i, rfl⟩
    exact (fixed_iff (lift i)).2 (stable i)
  · rintro _ ⟨i, rfl⟩ b hle hb hfix
    have hn : b.val ≠ ⊥ := by
      intro hz
      apply hb
      refine botCriterion b ?_
      refine (ord b ⊥).2 ?_
      rw [hz]
      exact bot_le
    apply Subtype.ext
    exact irr i b.val ((ord b (lift i)).1 hle) hn ((fixed_iff b).1 hfix)

end Q473.SimpleLift350
