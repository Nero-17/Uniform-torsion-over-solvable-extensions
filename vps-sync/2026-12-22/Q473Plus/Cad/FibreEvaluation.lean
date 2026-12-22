import Mathlib

open TensorProduct
namespace Q473Plus.Cad

theorem fibre_evaluation {K k T S A : Type} [Field K] [Field k] [Algebra K k]
    [CommRing T] [Algebra K T] [CommRing S] [Algebra k S] [Algebra K S]
    [CommRing A] [Algebra K A] (q : k ⊗[K] T ≃ₐ[k] S)
    (ι : T →ₐ[K] S) (compat : ∀ z, q (1 ⊗ₜ[K] z) = ι z)
    (ψ : T →ₐ[K] A) (y : A →ₐ[K] k) :
    ∃ v : S →ₐ[k] k, ∀ z, v (ι z) = y (ψ z) := by
  let eval : k ⊗[K] T →ₐ[K] k :=
    Algebra.TensorProduct.lift (AlgHom.id K k) (y.comp ψ) (fun _ _ => Commute.all _ _)
  have eval_one (z : T) : eval (1 ⊗ₜ[K] z) = y (ψ z) := by
    simp [eval]
  let ev : k ⊗[K] T →ₐ[k] k :=
    { eval.toRingHom with
      commutes' := by
        intro a
        change eval (a ⊗ₜ[K] (1 : T)) = algebraMap k k a
        simp [eval] }
  refine ⟨ev.comp q.symm.toAlgHom, ?_⟩
  intro z
  change ev (q.symm (ι z)) = y (ψ z)
  rw [← compat, q.symm_apply_apply]
  exact eval_one z

end Q473Plus.Cad

