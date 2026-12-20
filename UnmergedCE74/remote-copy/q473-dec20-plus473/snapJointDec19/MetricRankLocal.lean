import Q473Plus.Effect.GroundRank

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.DepthBridge Q473.ModelBridge

theorem fixed_rank_local {K : Type} [Field K] (A : AbelianVariety K)
    {T : Type} [AddCommGroup T] (r : ↥(groundOrder A) →+* Module.End ℤ T)
    (b : T ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ)) (inj : Function.Injective r) :
    Module.Free ℤ ↥(groundOrder A) ∧ Module.Finite ℤ ↥(groundOrder A) ∧
      Module.finrank ℤ ↥(groundOrder A) ≤ (2*A.dim)^2 := by
  letI : Module.Free ℤ T := Module.Free.of_equiv b.symm
  letI : Module.Finite ℤ T := Module.Finite.of_injective b.toLinearMap b.injective
  let L : ↥(groundOrder A) →ₗ[ℤ] (T →ₗ[ℤ] T) := r.toAddMonoidHom.toIntLinearMap
  have hinj : Function.Injective L := inj
  letI : Module.Finite ℤ ↥(groundOrder A) := Module.Finite.of_injective L hinj
  letI : Module.Free ℤ ↥(groundOrder A) :=
    Module.Free.of_equiv (LinearEquiv.ofInjective L hinj).symm
  refine ⟨inferInstance, inferInstance, (LinearMap.finrank_le_finrank_of_injective hinj).trans ?_⟩
  rw [Module.finrank_linearMap, b.finrank_eq]
  simp [pow_two]

end Q473Plus.Effect.RankTables
