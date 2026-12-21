import Q473VolumeTensorCenters
import Q473VolumeTensorSeparation

open Module
namespace Q473Plus.Cad

noncomputable def volume_tensor_cover_pt
    {R M I D : Type} [CommRing R] [Algebra R ℂ] [CommRing M] [Algebra R M]
    [Fintype I] [Fintype (TensorProduct R ℂ M →ₐ[ℂ] ℂ)]
    [IsReduced (TensorProduct R ℂ M)]
    (frame : Module.Basis I R M)
    (points : D ≃ (TensorProduct R ℂ M →ₐ[ℂ] ℂ)) :
    TensorProduct R ℂ M ≃ₗ[ℂ] (D → ℂ) := by
  letI : FiniteDimensional ℂ (TensorProduct R ℂ M) :=
    Module.Finite.of_basis (Module.Basis.baseChange ℂ frame)
  let reindex : ((TensorProduct R ℂ M →ₐ[ℂ] ℂ) → ℂ) ≃ₗ[ℂ] (D → ℂ) := {
    toFun := fun f d => f (points d)
    invFun := fun f p => f (points.symm p)
    left_inv := fun f => by funext p; simp
    right_inv := fun f => by funext d; simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact (volume_center_evaluation (TensorProduct R ℂ M)
    (volume_tensor_separation frame)).toLinearEquiv.trans reindex

theorem volume_tensor_cover_degree
    {R K M U I D : Type} [CommRing R] [Field K] [Algebra R K] [Algebra R ℂ]
    [CommRing M] [Algebra R M] [AddCommGroup U] [Module K U] [Fintype I] [Fintype D]
    [Fintype (TensorProduct R ℂ M →ₐ[ℂ] ℂ)] [IsReduced (TensorProduct R ℂ M)]
    (frame : Module.Basis I R M) (generic : TensorProduct R K M ≃ₗ[K] U)
    (points : D ≃ (TensorProduct R ℂ M →ₐ[ℂ] ℂ)) :
    finrank K U = Fintype.card D :=
  volume_free_fibre_rank frame generic (volume_tensor_cover_pt frame points)

#print axioms volume_tensor_cover_degree
end Q473Plus.Cad

