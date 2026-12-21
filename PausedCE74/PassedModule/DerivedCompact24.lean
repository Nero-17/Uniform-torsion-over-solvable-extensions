import DerivedCover24

namespace Q473Plus.Lie.Grid.Model
open scoped commutatorElement

variable {G M : Type*} [Group G] [Group M]
  [TopologicalSpace M] [IsTopologicalGroup M]

theorem derived_compact_cover24 [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space M] (τ : G →* M) (hc : Continuous τ) (U : Subgroup M) (S : Subgroup G)
    (hr : U ≤ τ.range) (inc : U.comap τ ≤ S)
    (D : ℕ → Subgroup M) (A : ℕ → Subgroup G)
    (d0 : D 0 = U) (a0 : A 0 = S)
    (ds : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup M).topologicalClosure)
    (step : ∀ n, A (n+1) = (⁅A n, A n⁆ : Subgroup G).topologicalClosure) :
    ∀ h, D h ≤ (A h).map τ := by
  refine derived_cover24 τ U S hr inc D A d0 a0 ds ?_ ?_
  · intro n
    rw [step]
    exact Subgroup.le_topologicalClosure _
  · intro n
    rw [step]
    change IsClosed (τ '' (closure (↑(⁅A n, A n⁆ : Subgroup G) : Set G)))
    exact (isClosed_closure.isCompact.image hc).isClosed

theorem derived_preimage24 (τ : G →* M) (D : Subgroup M) (A : Subgroup G)
    (cover : D ≤ A.map τ) (P : M → Prop) :
    (∀ a : D.comap τ, P (τ a.val)) ↔ ∀ u ∈ D, P u := by
  constructor
  · intro fixed u hu
    obtain ⟨g, _, rfl⟩ := cover hu
    exact fixed ⟨g, hu⟩
  · intro fixed a
    exact fixed _ a.property

end Q473Plus.Lie.Grid.Model
