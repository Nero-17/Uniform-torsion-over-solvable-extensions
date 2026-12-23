import Mathlib

namespace Q473.TMap2842

theorem tensor_semilinear {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    (f : A →+* B) (u : M →ₛₗ[f] N) (m : ℕ) :
    ∃ F : PiTensorProduct A (fun _ : Fin m => M) →ₛₗ[f]
        PiTensorProduct B (fun _ : Fin m => N),
      (∀ x : Fin m → M, F (PiTensorProduct.tprod A x) =
        PiTensorProduct.tprod B (fun i => u (x i))) ∧
      ∀ (a : A) (z : PiTensorProduct A (fun _ : Fin m => M)),
        F (a • z) = f a • F z := by
  letI : Module A (PiTensorProduct B (fun _ : Fin m => N)) := Module.compHom _ f
  let t := PiTensorProduct.tprod B (s := fun _ : Fin m => N)
  have upd (x : Fin m → M) (i : Fin m) (y : M) :
      (fun j => u (Function.update x i y j)) =
        Function.update (fun j => u (x j)) i (u y) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  let d : MultilinearMap (RingHom.id A) (fun _ : Fin m => M)
      (PiTensorProduct B (fun _ : Fin m => N)) :=
    MultilinearMap.mk' (fun x => t (fun i => u (x i)))
      (by
        intro x i y z
        simp only [upd, map_add, MultilinearMap.map_update_add])
      (by
        intro x i a y
        simp only [upd, map_smulₛₗ, MultilinearMap.map_update_smul]
        <;> rfl)
  let g := PiTensorProduct.lift d
  let F : PiTensorProduct A (fun _ : Fin m => M) →ₛₗ[f]
      PiTensorProduct B (fun _ : Fin m => N) := {
    toFun := g
    map_add' := fun x y => g.map_add x y
    map_smul' := fun a x => g.map_smul a x
  }
  refine ⟨F, ?_, fun a z => F.map_smulₛₗ a z⟩
  intro x
  change PiTensorProduct.lift d (PiTensorProduct.tprod A x) = d x
  rw [PiTensorProduct.lift.tprod]

end Q473.TMap2842
