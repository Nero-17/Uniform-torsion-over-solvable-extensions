import Mathlib

namespace Q473Plus.Effect.Degree

theorem doubleDualLine_injective {K : Type} [Field K] (A : Subring K)
    (M : Submodule A K) (one : (1 : K) ∈ M)
    (den : ∃ d : A, d ≠ 0 ∧ ∀ x : M, (d : K) * x.val ∈ A) :
    Function.Injective (Module.Dual.eval A M) := by
  obtain ⟨d,hd,mem⟩ := den
  let f : M →ₗ[A] A :=
    { toFun := fun x => ⟨(d : K) * x.val, mem x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact mul_add (d : K) x.val y.val
      map_smul' := by
        intro a x
        apply Subtype.ext
        change (d : K) * ((a : K) * x.val) = (a : K) * ((d : K) * x.val)
        exact mul_left_comm _ _ _ }
  intro x y h
  have eq : f x = f y := DFunLike.congr_fun h f
  have nz : (d : K) ≠ 0 := fun e => hd (Subtype.ext e)
  apply Subtype.ext
  exact mul_left_cancel₀ nz (congrArg (fun a : A => (a : K)) eq)

end Q473Plus.Effect.Degree

