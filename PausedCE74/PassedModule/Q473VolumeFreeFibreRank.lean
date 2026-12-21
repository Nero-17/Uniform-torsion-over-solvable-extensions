import Mathlib

namespace Q473Plus.Cad

theorem volume_free_fibre_rank
    {R K k M U D I : Type} [CommRing R] [Field K] [Field k]
    [Algebra R K] [Algebra R k] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module K U] [Fintype D] [Fintype I]
    (basis : Module.Basis I R M)
    (generic : TensorProduct R K M ≃ₗ[K] U)
    (closed : TensorProduct R k M ≃ₗ[k] (D → k)) :
    Module.finrank K U = Fintype.card D := by
  classical
  calc
    _ = Fintype.card I :=
      Module.finrank_eq_card_basis ((Module.Basis.baseChange K basis).map generic)
    _ = Module.finrank k (D → k) :=
      (Module.finrank_eq_card_basis ((Module.Basis.baseChange k basis).map closed)).symm
    _ = Fintype.card D := Module.finrank_eq_card_basis (Pi.basisFun k D)

theorem volume_free_fibre_center_count
    {R K M U A I : Type} [CommRing R] [Field K] [Algebra R K] [Algebra R ℂ]
    [AddCommGroup M] [Module R M] [AddCommGroup U] [Module K U]
    [CommRing A] [Algebra ℂ A] [Fintype (A →ₐ[ℂ] ℂ)] [Fintype I]
    (basis : Module.Basis I R M)
    (generic : TensorProduct R K M ≃ₗ[K] U)
    (closed : TensorProduct R ℂ M ≃ₗ[ℂ] A)
    (evaluation : A ≃ₐ[ℂ] ((A →ₐ[ℂ] ℂ) → ℂ)) :
    Fintype.card (A →ₐ[ℂ] ℂ) = Module.finrank K U :=
  (volume_free_fibre_rank basis generic (closed.trans evaluation.toLinearEquiv)).symm

#print axioms volume_free_fibre_rank
#print axioms volume_free_fibre_center_count
end Q473Plus.Cad
