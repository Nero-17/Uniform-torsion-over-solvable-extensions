import IImageGalois
import TateGeo19

namespace Q473Plus.Cad.Fiber7
variable {K E : Type} [Field K] [Field E]
  (e : K ≃+* E) (c : AlgebraicClosure K ≃+* AlgebraicClosure E)
  (sq : ∀ x : K, c (algebraMap K (AlgebraicClosure K) x) =
    algebraMap E (AlgebraicClosure E) (e x))

noncomputable def geo20GalAux
    (square : ∀ x : K, c (algebraMap K (AlgebraicClosure K) x) =
      algebraMap E (AlgebraicClosure E) (e x))
    (σ : Field.absoluteGaloisGroup K) : Field.absoluteGaloisGroup E where
  toRingEquiv := (c.symm.trans σ.toRingEquiv).trans c
  commutes' y := by
    obtain ⟨x, rfl⟩ := e.surjective y
    change c (σ.toAlgHom (c.symm (algebraMap E (AlgebraicClosure E) (e x)))) = _
    rw [← square x, c.symm_apply_apply, σ.toAlgHom.commutes]

noncomputable def geo20Gal
    (square : ∀ x : K, c (algebraMap K (AlgebraicClosure K) x) =
      algebraMap E (AlgebraicClosure E) (e x)) :
    Field.absoluteGaloisGroup K ≃* Field.absoluteGaloisGroup E where
  toFun := geo20GalAux e c square
  invFun := geo20GalAux e.symm c.symm (by
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← square x, c.symm_apply_apply, e.symm_apply_apply])
  left_inv σ := by
    apply AlgEquiv.ext
    intro x
    change c.symm (c (σ.toAlgHom (c.symm (c x)))) = σ.toAlgHom x
    rw [c.symm_apply_apply, c.symm_apply_apply]
  right_inv τ := by
    apply AlgEquiv.ext
    intro y
    change c (c.symm (τ.toAlgHom (c (c.symm y)))) = τ.toAlgHom y
    rw [c.apply_symm_apply, c.apply_symm_apply]
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro y
    change c (σ.toAlgHom (τ.toAlgHom (c.symm y))) = c (σ.toAlgHom (c.symm (c (τ.toAlgHom (c.symm y)))))
    rw [c.symm_apply_apply]

theorem geo20Gal_apply (σ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure K) :
    (geo20Gal e c sq σ).toAlgHom (c x) = c (σ.toAlgHom x) := by
  change c (σ.toAlgHom (c.symm (c x))) = _
  rw [c.symm_apply_apply]

end Q473Plus.Cad.Fiber7

namespace Q473Plus.Cad.LevelThree
variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)

noncomputable def gal20 : Field.absoluteGaloisGroup K ≃* Field.absoluteGaloisGroup E :=
  Fiber7.geo20Gal e (closure19 e) (closure19_commutes e)

theorem gal20_apply (σ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure K) :
    (gal20 e σ).toAlgHom (closure19 e x) = closure19 e (σ.toAlgHom x) :=
  Fiber7.geo20Gal_apply e (closure19 e) (closure19_commutes e) σ x

end Q473Plus.Cad.LevelThree


