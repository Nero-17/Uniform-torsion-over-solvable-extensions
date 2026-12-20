import Mathlib

namespace Q473Plus.Effect.Degree

lemma product_tensor_scalar {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (x : ∀ i, V i) (g : I → K) (i : I) (z : K) :
    z • PiTensorProduct.tprod K (fun j => g j • x j) =
      PiTensorProduct.tprod K (fun j => (if j = i then g j * z else g j) • x j) := by
  have h : (fun j => (if j = i then g j * z else g j) • x j) =
      Function.update (fun j => g j • x j) i (z • (g i • x i)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [smul_smul, mul_comm]
    · simp [hj, Function.update_of_ne hj]
  rw [h, MultilinearMap.map_update_smul, Function.update_eq_self, RingHom.id_apply]

end Q473Plus.Effect.Degree

