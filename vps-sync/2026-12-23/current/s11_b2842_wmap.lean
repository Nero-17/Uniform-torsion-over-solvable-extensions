import Mathlib.LinearAlgebra.ExteriorPower.Basic

namespace Q473.Exterior2842
open exteriorPower

variable {A B M N : Type*} [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  {f : A →+* B} (u : M →ₛₗ[f] N) (n : ℕ)

/-- Restrict scalars only on the target exterior power. -/
noncomputable def lift :
    { F : (⋀[A]^n M) →ₛₗ[f] (⋀[B]^n N) //
      ∀ v : Fin n → M, F (ιMulti A n v) = ιMulti B n (u ∘ v) } := by
  letI := Module.compHom (⋀[B]^n N) f
  let alt : AlternatingMap A M (⋀[B]^n N) (Fin n) :=
    { toFun := fun v => ιMulti B n (u ∘ v)
      map_update_add' := by
        intro d v i x y
        simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
      map_update_smul' := by
        intro d v i a x
        change ιMulti B n (u ∘ Function.update v i (a • x)) =
          f a • ιMulti B n (u ∘ Function.update v i x)
        rw [Function.comp_update, Function.comp_update, map_smulₛₗ,
          AlternatingMap.map_update_smul]
      map_eq_zero_of_eq' := by
        intro v i j h hij
        exact (ιMulti B n).map_eq_zero_of_eq (u ∘ v) (i := i) (j := j) (congrArg u h) hij }
  let L := alternatingMapLinearEquiv alt
  refine ⟨{ toFun := L, map_add' := L.map_add, map_smul' := L.map_smul }, ?_⟩
  intro v
  exact alternatingMapLinearEquiv_apply_ιMulti alt v

noncomputable def wmap : (⋀[A]^n M) →ₛₗ[f] (⋀[B]^n N) := (lift u n).val

@[simp] theorem wmap_ιMulti (v : Fin n → M) :
    wmap u n (ιMulti A n v) = ιMulti B n (u ∘ v) :=
  (lift u n).property v

end Q473.Exterior2842
