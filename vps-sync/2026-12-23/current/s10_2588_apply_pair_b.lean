import Mathlib

namespace Q473.CE74

theorem s10_2588_apply_pair_b {K V W U T : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] [AddCommGroup T] [Module K T]
    (sourceRestriction : V →ₗ[K] U) (targetRestriction : W →ₗ[K] T)
    (openIdentification : U ≃ₗ[K] T) (sections : Submodule K V)
    (transfer : sections →ₗ[K] W)
    (faithful : Function.Injective sourceRestriction)
    (compatible : ∀ s : sections, targetRestriction (transfer s) =
      openIdentification (sourceRestriction (s : V))) :
    Function.Injective transfer := by
  intro s t h
  apply Subtype.ext
  apply faithful
  apply openIdentification.injective
  exact (compatible s).symm.trans ((congrArg targetRestriction h).trans (compatible t))

end Q473.CE74
