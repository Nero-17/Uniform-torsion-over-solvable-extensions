import Mathlib

namespace Q473.CE74.Generic2520
open Filter Module

/-- Sections on nonempty opens are viewed in the generic fibre.
The per-vector clearing condition is uniform in the open.
Restriction maps in this realization are inclusions. -/
theorem lower_on_opens {K L U : Type} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    {d : ℕ} (b : Basis (Fin d) K L)
    (lower : ℕ → U → Submodule ℂ K) (target : U → Submodule ℂ L)
    (clear : ∀ i : Fin d, ∀ᶠ n : ℕ in atTop,
      ∀ u : U, ∀ f ∈ lower n u, f • b i ∈ target u) :
    ∃ n : ℕ, ∃ emb : ∀ u : U, (Fin d → lower n u) →ₗ[ℂ] target u,
      (∀ u, Function.Injective (emb u)) ∧
      ∀ (u v : U) (x : Fin d → lower n u) (y : Fin d → lower n v), (∀ i, (x i : K) = (y i : K)) →
        (emb u x : L) = (emb v y : L) := by
  classical
  have simultaneous : ∀ᶠ n : ℕ in atTop, ∀ i : Fin d,
      ∀ u : U, ∀ f ∈ lower n u, f • b i ∈ target u :=
    eventually_all.mpr clear
  obtain ⟨n, hn⟩ := simultaneous.exists
  let lift (u : U) : (Fin d → lower n u) →ₗ[ℂ] (Fin d → K) :=
    LinearMap.pi fun i => (lower n u).subtype.comp (LinearMap.proj i)
  let emb (u : U) : (Fin d → lower n u) →ₗ[ℂ] target u :=
    (((b.equivFun.symm.restrictScalars ℂ).toLinearMap).comp (lift u)).codRestrict
      (target u) (by
        intro x
        change b.equivFun.symm (fun i => (x i).val) ∈ target u
        rw [Basis.equivFun_symm_apply]
        exact (target u).sum_mem fun i _ => hn i u _ (x i).property)
  refine ⟨n, emb, ?_, ?_⟩
  · intro u x y h
    have hxy : b.equivFun.symm (fun i => (x i).val) =
        b.equivFun.symm (fun i => (y i).val) := congrArg Subtype.val h
    exact funext fun i => Subtype.ext (congrFun (b.equivFun.symm.injective hxy) i)
  · intro u v x y h
    exact congrArg b.equivFun.symm (funext h)

end Q473.CE74.Generic2520
