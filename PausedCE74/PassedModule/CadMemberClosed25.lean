import CadMemberImage25

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem cad_member_closed25 {g d : ℕ} (i : Member g d)
    {L : Type} [Field L] [NumberField L]
    (E : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L E]
    (base : i.K ≃+* ↥E)
    [TopologicalSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)]
    [CompactSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    (ρ : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* Γ) (cont : Continuous ρ)
    (point : ∀ x : E, IsClosed {σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L | σ (E.val x) = E.val x}) :
    Module.finrank ℚ L ≤ d ∧
    ∃ H : Subgroup ρ.range, H.map ρ.range.subtype = (ρ.comp (cadForgetBase25 E)).range ∧
      IsOpen (H : Set ρ.range) ∧ H.FiniteIndex ∧ H.index ∣ (cadForgetBase25 E).range.index ∧
      0 < H.index ∧ H.index ≤ Module.finrank L E ∧ H.index ≤ d := by
  apply cad_member_image25 i E base ρ cont
  have h : ((cadForgetBase25 E).range : Set (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)) =
      ⋂ x : E, {σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L | σ (E.val x) = E.val x} := by
    ext σ
    rw [Set.mem_iInter]
    exact cadForgetBase25_mem E σ
  rw [h]
  exact isClosed_iInter point

theorem cad_member_eval25 {g d : ℕ} (i : Member g d)
    {L : Type} [Field L] [NumberField L]
    (E : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L E]
    (base : i.K ≃+* ↥E)
    [TopologicalSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)]
    [CompactSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    (ρ : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* Γ) (cont : Continuous ρ)
    [TopologicalSpace (AlgebraicClosure L)] [T2Space (AlgebraicClosure L)]
    [ContinuousSMul (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) (AlgebraicClosure L)] :
    Module.finrank ℚ L ≤ d ∧
    ∃ H : Subgroup ρ.range, H.map ρ.range.subtype = (ρ.comp (cadForgetBase25 E)).range ∧
      IsOpen (H : Set ρ.range) ∧ H.FiniteIndex ∧ H.index ∣ (cadForgetBase25 E).range.index ∧
      0 < H.index ∧ H.index ≤ Module.finrank L E ∧ H.index ≤ d := by
  apply cad_member_closed25 i E base ρ cont
  intro x
  change IsClosed {σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L | σ • (E.val x) = E.val x}
  exact isClosed_eq (continuous_id.smul continuous_const) continuous_const

end Q473Plus.Cad
