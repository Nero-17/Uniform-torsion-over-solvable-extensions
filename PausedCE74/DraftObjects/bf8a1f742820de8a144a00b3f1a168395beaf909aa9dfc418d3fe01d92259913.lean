import PowerFrame99
open scoped Matrix
namespace Cartier473
variable {k U V ι : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [Fintype ι]
noncomputable def frameMatrix105 (A : Module.Basis ι k U)
    (B : Module.Basis ι k V) (T : U ≃ₗ[k] V) : Matrix ι ι k :=
  fun i j => B.repr (T (A i)) j
theorem frameChange105 (A : Module.Basis ι k U) (B : Module.Basis ι k V)
    (T : U ≃ₗ[k] V) (ev : V →ₗ[k] k) :
    frameMatrix105 A B T *ᵥ (fun j => ev (B j)) =
      fun i => ev (T (A i)) := by
  funext i
  change (∑ j, B.repr (T (A i)) j * ev (B j)) = _
  simpa only [map_sum, map_smul, smul_eq_mul] using
    congrArg ev (B.sum_repr (T (A i)))
theorem frameRoundTrip105 (A : Module.Basis ι k U) (B : Module.Basis ι k V)
    (T : U ≃ₗ[k] V) (ev : V →ₗ[k] k) :
    frameMatrix105 B A T.symm *ᵥ (frameMatrix105 A B T *ᵥ
      (fun j => ev (B j))) = fun j => ev (B j) := by
  rw [frameChange105]
  change frameMatrix105 B A T.symm *ᵥ
      (fun i => (ev.comp T.toLinearMap) (A i)) = _
  rw [frameChange105]
  funext i
  simp
end Cartier473
