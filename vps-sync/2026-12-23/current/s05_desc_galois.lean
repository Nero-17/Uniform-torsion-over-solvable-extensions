import Mathlib

namespace Q473.DescGalois

theorem fixed {X : Type*} (σ Tp Tq f : Equiv.Perm X)
    (hp : ∀ x, σ (Tp x) = Tp (σ x)) (hq : ∀ x, σ (Tq x) = Tq (σ x))
    (hf : ∀ x, f x = Tq.symm (Tp x)) :
    σ.symm.trans (f.trans σ) = f ∧
      ∀ x, f.symm (σ (f (σ.symm x))) = x := by
  have key (x : X) : σ (f (σ.symm x)) = f x := by
    apply Tq.injective
    rw [← hq, hf, Tq.apply_symm_apply, hp, σ.apply_symm_apply,
      hf, Tq.apply_symm_apply]
  constructor
  · exact Equiv.ext key
  · intro x
    rw [key, f.symm_apply_apply]

end Q473.DescGalois
