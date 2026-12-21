import MarkingRelativeNative93
import RegularFreeLocusNative91
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

variable [Fintype (V ≃ₗ[ZMod 3] W)]

noncomputable def markingWeighted93 {ι : Type}
    (weight : (V ≃ₗ[ZMod 3] W) → ι → Ω) (p : V ≃ₗ[ZMod 3] W)
    (v : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω)) (i : ι) : Ω :=
  ∑ r : V ≃ₗ[ZMod 3] W, weight r i * v.val (markingRelative93 p r)

theorem marking_weighted_diag93 {ι : Type}
    (weight : (V ≃ₗ[ZMod 3] W) → ι → Ω) (p : V ≃ₗ[ZMod 3] W)
    (u : V ≃ₗ[ZMod 3] V) (v : ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω)) :
    markingWeighted93 weight (markingRight90 p u) (shiftFree91 v u) =
      markingWeighted93 weight p v := by
  funext i
  unfold markingWeighted93
  apply Finset.sum_congr rfl
  intro r _
  change weight r i * v.val (u * markingRelative93 (markingRight90 p u) r) = _
  rw [relative_shift93]

#print axioms marking_weighted_diag93
end Q473Plus.Lie.Grid.Model
