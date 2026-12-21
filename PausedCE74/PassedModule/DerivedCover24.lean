import DerivedFix24

namespace Q473Plus.Lie.Grid.Model
open scoped commutatorElement

variable {G M : Type*} [Group G] [Group M]
  [TopologicalSpace M] [IsTopologicalGroup M]

theorem derived_cover24 (τ : G →* M) (U : Subgroup M) (S : Subgroup G)
    (hr : U ≤ τ.range) (inc : U.comap τ ≤ S)
    (D : ℕ → Subgroup M) (A : ℕ → Subgroup G)
    (d0 : D 0 = U) (a0 : A 0 = S)
    (ds : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup M).topologicalClosure)
    (asuc : ∀ n, (⁅A n, A n⁆ : Subgroup G) ≤ A (n+1))
    (closed : ∀ n, IsClosed (↑((A (n+1)).map τ) : Set M)) :
    ∀ h, D h ≤ (A h).map τ := by
  intro h
  induction h with
  | zero =>
    rw [d0, a0]
    intro u hu
    obtain ⟨g, rfl⟩ := hr hu
    exact ⟨g, inc hu, rfl⟩
  | succ n ih =>
    rw [ds]
    refine Subgroup.topologicalClosure_minimal _ ?_ (closed n)
    have hcomm : (⁅D n, D n⁆ : Subgroup M) ≤
        ⁅(A n).map τ, (A n).map τ⁆ := Subgroup.commutator_mono ih ih
    apply hcomm.trans
    rw [← Subgroup.map_commutator]
    exact Subgroup.map_mono (asuc n)

end Q473Plus.Lie.Grid.Model

