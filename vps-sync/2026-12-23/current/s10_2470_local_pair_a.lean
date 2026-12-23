import Mathlib

namespace Q473.Meridians2470

theorem uniqueExtension {G H A : Type*} [Group G] [Group H] [Zero A]
    (ρ : G →* H) (s : Set G) (gen : Subgroup.closure s = ⊤)
    (level : Subgroup H) (tf : ∀ h ∈ level, IsOfFinOrder h → h = 1)
    (triv : ∀ g ∈ s, ρ g ∈ level)
    (finite : ∀ g ∈ s, IsOfFinOrder (ρ g))
    (log : H → A) (logOne : log 1 = 0) :
    (∃! ψ : Multiplicative (ZMod 1) →* H, ∀ g, ψ 1 = ρ g) ∧ ∀ g, log (ρ g) = 0 := by
  have le : Subgroup.closure s ≤ ρ.ker := by
    rw [Subgroup.closure_le]
    intro g hg
    exact MonoidHom.mem_ker.mpr (tf _ (triv g hg) (finite g hg))
  rw [gen] at le
  have h : ∀ g, ρ g = 1 := fun g => MonoidHom.mem_ker.mp (le (Subgroup.mem_top g))
  constructor
  · refine ⟨1, fun g => (h g).symm, ?_⟩
    intro ψ hψ
    ext x
    rw [Subsingleton.elim x 1]
    exact (hψ 1).trans (h 1)
  · intro g
    rw [h g, logOne]

end Q473.Meridians2470