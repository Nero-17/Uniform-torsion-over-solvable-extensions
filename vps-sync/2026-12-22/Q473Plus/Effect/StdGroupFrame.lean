import Q473Plus.Effect.PointTransform

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.RankTables

abbrev normVectors (r : ℕ) (Ω : Type) [Field Ω] :=
  {a : Fin r → Ω // normalized a}

variable {Ω : Type} [Field Ω] {r : ℕ}

theorem normFrame_ne (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (a : normVectors r Ω) :
    f a.val ≠ 0 := by
  obtain ⟨ha,_⟩ := a.property
  simpa using ha

private noncomputable def normFramePoint (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (a : normVectors r Ω) : normVectors r Ω :=
  ⟨normalizeProjective (f a.val) (normFrame_ne f a),
    normalized_normalizeProjective _ _⟩

private theorem normFrame_cancel (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (a : normVectors r Ω) : normFramePoint f.symm (normFramePoint f a) = a :=
  Subtype.ext (normalized_point_cancel f a.val a.property (normFrame_ne f a)
    (normFrame_ne f.symm (normFramePoint f a)))

noncomputable def normFrame (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    normVectors r Ω ≃ normVectors r Ω where
  toFun := normFramePoint f
  invFun := normFramePoint f.symm
  left_inv := normFrame_cancel f
  right_inv := normFrame_cancel f.symm

theorem normFrame_val (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (a : normVectors r Ω) :
    (normFrame f a).val = normalizeProjective (f a.val) (normFrame_ne f a) := rfl

theorem normFrame_scale (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (a : normVectors r Ω) :
    ∃ c : Ω, c ≠ 0 ∧ (normFrame f a).val = c • f a.val :=
  normalizeProjective_smul_witness (f a.val) (normFrame_ne f a)

end Q473Plus.Effect.Atlas.Query

