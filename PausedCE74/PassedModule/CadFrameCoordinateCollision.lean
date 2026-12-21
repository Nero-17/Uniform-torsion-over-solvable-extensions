import CadAdjoinReframe
import CadGaloisFramePoint

namespace Q473Plus.Cad

-- CE74 2970. A collision of marked coordinate systems preserves the coordinate field.
theorem frame_coordinate_collision2970 {K L G I : Type} [Field K] [Field L] [Algebra K L]
    [Group G] (r s : G → I → L) (a : G)
    (same : ∀ j i, s j i = r (a * j) i) :
    Set.range s = Set.range r ∧ frameAdjoin2970 K s = frameAdjoin2970 K r := by
  have hs : s = fun j => r (a * j) := funext fun j => funext (same j)
  subst s
  constructor
  · ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨a * j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨a⁻¹ * j, by simp⟩
  · exact frameAdjoin_reframe2970 K r (Equiv.mulLeft a)

-- The stabilizer of the shifted point is conjugated by the change of frame.
theorem regularFree_reframe_embed2970 {K L M G : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Group G] (σ : L →ₐ[K] M) (v : G → L) (a : G) :
    regularFree25 (fun j => σ (v (a * j))) ↔ regularFree25 v := by
  constructor
  · intro free g hg
    have h : a⁻¹ * g * a = 1 := by
      apply free
      intro j
      apply congrArg σ
      simpa only [mul_assoc, mul_inv_cancel_left] using hg (a * j)
    calc
      g = a * (a⁻¹ * g * a) * a⁻¹ := by group
      _ = 1 := by rw [h]; group
  · intro free g hg
    have h : a * g * a⁻¹ = 1 := by
      apply free
      intro j
      simpa only [mul_assoc, mul_inv_cancel_left] using σ.injective (hg (a⁻¹ * j))
    calc
      g = a⁻¹ * (a * g * a⁻¹) * a := by group
      _ = 1 := by rw [h]; group

end Q473Plus.Cad
