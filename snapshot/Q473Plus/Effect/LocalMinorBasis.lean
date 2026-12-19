import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace Q473Plus.Effect.Payload
open Module

theorem local_minor_basis {S M : Type} [CommRing S] [AddCommGroup M] [Module S M]
    {m : ℕ} (v : Fin m → M) (t : M →ₗ[S] (Fin m → S)) (ht : Function.Injective t)
    (hu : IsUnit (Matrix.of fun i j => t (v j) i).det) :
    ∃ b : Basis (Fin m) S M, ∀ i, b i = v i := by
  let A := Matrix.of fun i j => t (v j) i
  have unit : IsUnit A := A.isUnit_iff_isUnit_det.mpr hu
  have li : LinearIndependent S (t ∘ v) := Matrix.linearIndependent_cols_of_isUnit unit
  have hv := LinearIndependent.of_comp t li
  have span : ⊤ ≤ Submodule.span S (Set.range v) := by
    have full : (Submodule.span S (Set.range v)).map t = ⊤ := by
      rw [Submodule.map_span, ← Set.range_comp]
      change Submodule.span S (Set.range A.col) = ⊤
      rw [← Matrix.range_mulVecLin]
      exact LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr unit)
    apply le_of_eq
    apply Submodule.map_injective_of_injective ht
    exact le_antisymm (full.symm ▸ le_top) (Submodule.map_mono le_top)
  refine ⟨Basis.mk hv span, fun i => ?_⟩
  rw [Basis.coe_mk]

end Q473Plus.Effect.Payload
