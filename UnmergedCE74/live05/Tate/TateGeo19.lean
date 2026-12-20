import IImageGalois

namespace Q473Plus.Cad.LevelThree

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)

noncomputable def closure19 : AlgebraicClosure K ≃+* AlgebraicClosure E :=
  IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure E) e

theorem closure19_commutes (x : K) :
    closure19 e (algebraMap K (AlgebraicClosure K) x) =
      algebraMap E (AlgebraicClosure E) (e x) := by
  unfold closure19
  rw [IsAlgClosure.equivOfEquiv_algebraMap]

theorem closure19_symm_commutes (x : E) :
    (closure19 e).symm (algebraMap E (AlgebraicClosure E) x) =
      algebraMap K (AlgebraicClosure K) (e.symm x) := by
  apply (closure19 e).injective
  rw [RingEquiv.apply_symm_apply, closure19_commutes, RingEquiv.apply_symm_apply]

end Q473Plus.Cad.LevelThree
