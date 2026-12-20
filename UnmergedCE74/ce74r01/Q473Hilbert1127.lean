import B1127

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry HilbertGroup

/-- Fibrewise bridge to the hyperplane premise of hilbert_theta_principal.
The Poincare diagonal formula and symmetric doubling formula are separate
geometric inputs. The symmetric difference torsion is derived here. -/
theorem hilbert1127_hyperplane {A S D : Scheme.{0}} (h : A ⟶ S) (d : D ⟶ S)
    (a : CategoryTheory.Limits.pullback h h ⟶ A)
    (ha : a ≫ h = CategoryTheory.Limits.pullback.fst h h ≫ h)
    (z : S ⟶ A) (hz : z ≫ h = 𝟙 S)
    (N : ℕ) (φ : A ⟶ D)
    {L : Type} [Field L] (b : Spec (.of L) ⟶ S)
    [AddCommGroup (HilbertFibre h b)] [AddCommGroup (HilbertFibre d b)]
    {Pic : Type*} [AddCommGroup Pic]
    (theta other poincare : Pic)
    (invPull doublePull : Pic →+ Pic)
    (symmTheta : invPull theta = theta) (symmOther : invPull other = other)
    (translation : Pic →+ (HilbertFibre h b →+ HilbertFibre d b))
    (principal : HilbertFibre h b ≃+ HilbertFibre d b)
    (rep : ∀ x, translation theta x = principal x)
    (repOther : ∀ x, translation other x = principal x)
    (picZero : ∀ t, translation t = 0 → invPull t = -t)
    (diagonal : poincare = doublePull theta - (2 : ℕ) • theta)
    (doubling : doublePull theta = (4 : ℕ) • theta)
    (mulCompat : ∀ x : HilbertFibre h b, multiple a ha z hz x (2*N) = (2*N) • x)
    (readback : ∀ x : HilbertFibre h b, (translation (N • poincare) x).val = x.val ≫ φ) :
    N • poincare = (2*N) • other ∧
    ∀ x : HilbertFibre h b, (principal (multiple a ha z hz x (2*N))).val = x.val ≫ φ := by
  have inKernel : translation (other - theta) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact AddMonoidHom.ext fun x => (repOther x).trans (rep x).symm
  have fixed := picZero (other - theta) inKernel
  rw [map_sub, symmOther, symmTheta] at fixed
  have torsion : (2 : ℕ) • (other - theta) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp fixed
  obtain ⟨_, power, identity⟩ := hilbert_poincare_power N theta other poincare torsion
    (by rw [diagonal, doubling]) translation principal rep
  refine ⟨power, fun x => ?_⟩
  rw [mulCompat x, identity x]
  exact readback x

end Q473Plus.Effect.Payload
