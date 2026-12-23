import Mathlib

namespace Q473.StableLattice350

variable {K G W : Type*} [Field K] [Group G] [AddCommGroup W] [Module K W]
    (ρ : G →* (W ≃ₗ[K] W)) (N : Subgroup G)

abbrev Stable := {U : Submodule K W // ∀ n ∈ N, ∀ x ∈ U, ρ n x ∈ U}

noncomputable def meetSet (S : Set (Stable ρ N)) : Stable ρ N :=
  ⟨sInf (Subtype.val '' S), by
    intro n hn x hx
    apply Submodule.mem_sInf.mpr
    rintro _ ⟨U, hU, rfl⟩
    exact U.property n hn x (Submodule.mem_sInf.mp hx U.val ⟨U, hU, rfl⟩)⟩

noncomputable def lattice : CompleteLattice (Stable ρ N) := by
  letI : InfSet (Stable ρ N) := ⟨meetSet ρ N⟩
  apply completeLatticeOfInf
  intro S
  change IsGLB S (meetSet ρ N S)
  constructor
  · intro U hU
    change sInf (Subtype.val '' S) ≤ U.val
    exact sInf_le ⟨U, hU, rfl⟩
  · intro V hV
    change V.val ≤ sInf (Subtype.val '' S)
    apply le_sInf
    rintro _ ⟨U, hU, rfl⟩
    exact hV hU

theorem stable_wf [FiniteDimensional K W] :
    WellFounded ((· < ·) : Stable ρ N → Stable ρ N → Prop) := by
  apply Subrelation.wf _ (measure (fun U : Stable ρ N => Module.finrank K U.val)).wf
  intro U V h
  exact Submodule.finrank_lt_finrank_of_lt (show U.val < V.val from h)

end Q473.StableLattice350
