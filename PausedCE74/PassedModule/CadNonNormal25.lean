import CadNonNormalIndex
import CadMemberFiberDegree

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

def cadForgetBase25 (E : IntermediateField K Ω) :
    (Ω ≃ₐ[↥E] Ω) →* (Ω ≃ₐ[K] Ω) where
  toFun σ := σ.restrictScalars K
  map_one' := by ext x; rfl
  map_mul' := by intro σ τ; ext x; rfl

theorem cadForgetBase25_mem (E : IntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) :
    σ ∈ (cadForgetBase25 E).range ↔ ∀ x : E, σ (E.val x) = E.val x := by
  constructor
  · rintro ⟨τ, rfl⟩ x
    exact τ.commutes x
  · intro h
    let τ : Ω ≃ₐ[↥E] Ω := { σ.toRingEquiv with commutes' := fun x => h x }
    exact ⟨τ, by ext x; rfl⟩

theorem cadForgetBase25_index [CharZero K] [IsAlgClosed Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] :
    0 < (cadForgetBase25 E).range.index ∧
      (cadForgetBase25 E).range.index ≤ Module.finrank K E :=
  nonnormal_index473 E.val (cadForgetBase25 E).range
    (fun σ => (cadForgetBase25_mem E σ).mpr)

theorem cad_member_restriction25 {g d : ℕ} (i : Member g d)
    {L : Type} [Field L] [NumberField L]
    (E : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L E]
    (base : i.K ≃+* ↥E) :
    Module.finrank ℚ L ≤ d ∧ 0 < (cadForgetBase25 E).range.index ∧
      (cadForgetBase25 E).range.index ≤ d := by
  obtain ⟨hl, he⟩ := Q473Plus.cad_member_fiber_degree i E base
  obtain ⟨hp, hi⟩ := cadForgetBase25_index E
  exact ⟨hl, hp, hi.trans he⟩

end Q473Plus.Cad
