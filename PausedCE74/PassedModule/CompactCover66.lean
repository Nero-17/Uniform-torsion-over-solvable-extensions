import CharDerived51
import DerivedCompact24

namespace Q473Plus.Effect.RankTables
open Q473Plus.Lie.Grid.Model
open scoped commutatorElement

theorem compact_cover66 {G M X : Type*} [Group G] [Group M]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    (τ : G →* M) (hc : Continuous τ) (B : Subgroup G)
    (hB : IsClosed (B : Set G)) (U : Subgroup M) (image : B.map τ = U)
    (D : ℕ → Subgroup M) (A : ℕ → Subgroup G)
    (d0 : D 0 = U) (a0 : A 0 = B)
    (ds : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup M).topologicalClosure)
    (step : ∀ n, A (n+1) = (⁅A n, A n⁆ : Subgroup G).topologicalClosure)
    (S : Set X) (act : M → X → X)
    (stable : ∀ z ∈ U, Set.MapsTo (act z) S S) :
    IsCompact (U : Set M) ∧ ∀ h, D h ≤ U ∧
      (∀ z ∈ D h, ∃ b ∈ A h, b ∈ B ∧ τ b = z ∧ Set.MapsTo (act (τ b)) S S) ∧
      (∀ b ∈ (D h).comap τ, Set.MapsTo (act (τ b)) S S) := by
  have hu : IsCompact (U : Set M) := by
    rw [← image]
    exact hB.isCompact.image hc
  have cover : ∀ h, D h ≤ (A h).map τ := by
    intro h
    induction h with
    | zero => exact le_of_eq (d0.trans (by rw [a0, image]))
    | succ n ih =>
      rw [ds]
      have closed : IsClosed (↑((A (n+1)).map τ) : Set M) := by
        rw [step]
        change IsClosed (τ '' (closure (↑(⁅A n, A n⁆ : Subgroup G) : Set G)))
        exact (isClosed_closure.isCompact.image hc).isClosed
      refine Subgroup.topologicalClosure_minimal _ ?_ closed
      have hcomm : (⁅D n, D n⁆ : Subgroup M) ≤
          ⁅(A n).map τ, (A n).map τ⁆ := Subgroup.commutator_mono ih ih
      apply hcomm.trans
      rw [← Subgroup.map_commutator, step]
      exact Subgroup.map_mono (Subgroup.le_topologicalClosure _)
  refine ⟨hu, ?_⟩
  intro h
  have inside := closed_derived_inside51 U hu.isClosed D d0 ds h
  refine ⟨inside, ?_, fun b hb => stable (τ b) (inside hb)⟩
  intro z hz
  obtain ⟨b,hb,rfl⟩ := cover h hz
  exact ⟨b,hb,closed_derived_inside51 B hB A a0 step h hb,rfl,stable _ (inside hz)⟩

#print axioms compact_cover66
end Q473Plus.Effect.RankTables
