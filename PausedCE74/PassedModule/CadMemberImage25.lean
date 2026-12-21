import CadPosIndex25
import CadNonNormal25

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem cad_member_image25 {g d : ℕ} (i : Member g d)
    {L : Type} [Field L] [NumberField L]
    (E : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L E]
    (base : i.K ≃+* ↥E)
    [TopologicalSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)]
    [CompactSpace (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    (ρ : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* Γ) (cont : Continuous ρ)
    (closed : IsClosed ((cadForgetBase25 E).range : Set (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))) :
    Module.finrank ℚ L ≤ d ∧
    ∃ H : Subgroup ρ.range, H.map ρ.range.subtype = (ρ.comp (cadForgetBase25 E)).range ∧
      IsOpen (H : Set ρ.range) ∧ H.FiniteIndex ∧ H.index ∣ (cadForgetBase25 E).range.index ∧
      0 < H.index ∧ H.index ≤ Module.finrank L E ∧ H.index ≤ d := by
  obtain ⟨hl, he⟩ := Q473Plus.cad_member_fiber_degree i E base
  obtain ⟨hp, hi⟩ := cadForgetBase25_index E
  obtain ⟨H, hm, ho, hf, hd, pos, le⟩ :=
    residue_range_index25 ρ cont (cadForgetBase25 E).range closed hp hi
  refine ⟨hl, H, hm.trans ?_, ho, hf, hd, pos, le, le.trans he⟩
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩

end Q473Plus.Cad
