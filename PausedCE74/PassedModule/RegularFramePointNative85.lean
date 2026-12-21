import RegularFreeTwistNative85
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem regular_frame_point85 {F : Type} [Group F] [TopologicalSpace F] [DiscreteTopology F]
    (ρ : Γ →* F) (cont : Continuous ρ) :
    ∃ v : F → Ω, (∀ g : Γ, ∀ x, v (ρ g * x) = g (v x)) ∧
      ∀ u : F, v u = v 1 → u = 1 := by
  have ho : IsOpen (ρ.ker : Set Γ) :=
    (isOpen_discrete ({1} : Set F)).preimage cont
  let C : ClosedSubgroup Γ := ⟨ρ.ker,ρ.ker.isClosed_of_isOpen ho⟩
  let L := IntermediateField.fixedField ρ.ker
  have hf : L.fixingSubgroup = ρ.ker := InfiniteGalois.fixingSubgroup_fixedField C
  letI : FiniteDimensional K L := by
    apply (InfiniteGalois.isOpen_iff_finite L).mp
    rw [hf]
    exact ho
  exact regular_free_twist85 ρ L hf

#print axioms regular_frame_point85
end Q473Plus.Lie.Grid.Model
