import Mathlib

namespace Q473Plus.Effect.Degree

theorem integral_coordinate_map {K M V J : Type} [Field K] (A : Subring K)
    [AddCommGroup M] [Module A M] [AddCommGroup V] [Module K V]
    (b : Module.Basis J K V) (f : M →ₗ[A] V) (hf : Function.Injective f)
    (h : ∀ s j, b.coord j (f s) ∈ A) :
    ∃ g : M →ₗ[A] (J → A), Function.Injective g ∧
      ∀ s j, (g s j : K) = b.coord j (f s) := by
  let g : M →ₗ[A] (J → A) :=
    { toFun := fun s j => ⟨b.coord j (f s), h s j⟩
      map_add' := by
        intro s t
        funext j
        apply Subtype.ext
        change b.coord j (f (s + t)) = b.coord j (f s) + b.coord j (f t)
        rw [map_add, map_add]
      map_smul' := by
        intro a s
        funext j
        apply Subtype.ext
        change b.coord j (f (a • s)) = (a : K) * b.coord j (f s)
        rw [map_smul]
        change b.coord j ((a : K) • f s) = _
        rw [map_smul, smul_eq_mul] }
  refine ⟨g, ?_, fun _ _ => rfl⟩
  intro s t e
  apply hf
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  exact congrArg (fun a : A => (a : K)) (congrFun e j)

end Q473Plus.Effect.Degree

