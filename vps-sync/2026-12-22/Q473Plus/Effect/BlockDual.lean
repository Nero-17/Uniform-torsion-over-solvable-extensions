import Mathlib

namespace Q473Plus.Effect.Degree

variable {K I : Type} [Field K] [Fintype I] {V : I → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

noncomputable def blockDual (f : ∀ i, Module.Dual K (V i)) :
    Module.Dual K (PiTensorProduct K V) :=
  PiTensorProduct.lift ((MultilinearMap.mkPiRing K I (1 : K)).compLinearMap f)

theorem blockDual_apply (f : ∀ i, Module.Dual K (V i)) (x : ∀ i, V i) :
    blockDual f (PiTensorProduct.tprod K x) = ∏ i, f i (x i) := by
  simp only [blockDual, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]

theorem blockDual_coord {J : I → Type} (b : ∀ i, Module.Basis (J i) K (V i))
    (j : ∀ i, J i) :
    (Basis.piTensorProduct b).coord j = blockDual (fun i => (b i).coord (j i)) := by
  unfold blockDual
  apply PiTensorProduct.lift.unique
  intro x
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
  exact Basis.piTensorProduct_repr_tprod_apply b x j

end Q473Plus.Effect.Degree

