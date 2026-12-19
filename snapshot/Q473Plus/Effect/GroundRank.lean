import Q473Plus.Effect.GroundCornerTables
import Q473.Main.Torus
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.DepthBridge Q473.ModelBridge

theorem ground_free_rank (comparison : IntegralComparison) {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) :
    Module.Free ℤ ↥(groundOrder A) ∧ Module.Finite ℤ ↥(groundOrder A) ∧
      Module.finrank ℤ ↥(groundOrder A) ≤ (2*A.dim)^2 := by
  rw [ground_fixed]
  obtain ⟨f,hf⟩ := comparison.actions A
  obtain ⟨hfree,hfin⟩ := baseOrder_free_finite A f hf
  refine ⟨hfree,hfin,?_⟩
  have hle : fixedEndRing A ⊥ ≤ geometricEndRing A := fun _ h => h.1
  let L : ↥(fixedEndRing A ⊥) →ₗ[ℤ] ((Fin (2*A.dim) → ℤ) →ₗ[ℤ] (Fin (2*A.dim) → ℤ)) :=
    (f.comp (Subring.inclusion hle)).toAddMonoidHom.toIntLinearMap
  have hinj : Function.Injective L := fun _ _ h =>
    Subtype.ext (congrArg (fun x : ↥(geometricEndRing A) => x.val) (hf h))
  refine (LinearMap.finrank_le_finrank_of_injective hinj).trans ?_
  rw [Module.finrank_linearMap]
  simp [pow_two]
end Q473Plus.Effect.RankTables
