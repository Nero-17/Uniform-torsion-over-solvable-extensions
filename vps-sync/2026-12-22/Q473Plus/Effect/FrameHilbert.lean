import Q473Plus.Effect.MatrixSubstitution
import Q473Plus.Effect.IdealDegree

namespace Q473Plus.Effect

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem degreePiece_finrank_transport (e : V ≃ₗ[K] V)
    (I J : Submodule K V) (D : ℕ → Submodule K V)
    (hi : ∀ x, e x ∈ J ↔ x ∈ I)
    (hd : ∀ n x, e x ∈ D n ↔ x ∈ D n) (n : ℕ) :
    Module.finrank K ↥(I ⊓ D n) = Module.finrank K ↥(J ⊓ D n) := by
  let l : ↥(I ⊓ D n) ≃ₗ[K] ↥(J ⊓ D n) := {
    toFun := fun x => ⟨e x.val, (hi _).mpr x.property.1, (hd n _).mpr x.property.2⟩
    invFun := fun y => ⟨e.symm y.val,
      (hi _).mp (by rw [e.apply_symm_apply]; exact y.property.1),
      (hd n _).mp (by rw [e.apply_symm_apply]; exact y.property.2)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
    map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
    map_smul' := fun a x => Subtype.ext (map_smul e a x.val) }
  exact l.finrank_eq

open MvPolynomial

theorem hilbertPiece_changeCoordinates {r : ℕ}
    (e : MvPolynomial (Fin r) K ≃ₐ[K] MvPolynomial (Fin r) K)
    (I : Ideal (MvPolynomial (Fin r) K))
    (hd : ∀ n p, e p ∈ homogeneousSubmodule (Fin r) K n ↔
      p ∈ homogeneousSubmodule (Fin r) K n) (n : ℕ) :
    Module.finrank K ↥(I.restrictScalars K ⊓ homogeneousSubmodule (Fin r) K n) =
      Module.finrank K ↥((Ideal.comap e.symm.toRingHom I).restrictScalars K ⊓
        homogeneousSubmodule (Fin r) K n) := by
  refine degreePiece_finrank_transport e.toLinearEquiv _ _
    (homogeneousSubmodule (Fin r) K) ?_ hd n
  intro p
  change e.symm (e p) ∈ I ↔ p ∈ I
  rw [e.symm_apply_apply]

end Q473Plus.Effect

