import Q473Hilbert1127

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry HilbertGroup

/-- Fibrewise bridge to the hyperplane premise of hilbert_theta_principal.
The Poincare diagonal formula and symmetric doubling formula are separate
geometric inputs. The symmetric difference torsion is derived here. -/
theorem hilbert1127_overlap_restriction473 {A S D : Scheme.{0}} (h : A ⟶ S) (d : D ⟶ S)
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
    (readback : ∀ x : HilbertFibre h b, (translation (N • poincare) x).val = x.val ≫ φ)
    {Global Intersection : Type*} [AddCommGroup Global] [AddCommGroup Intersection]
    (bundle : Global) (localPull : Global →+ Pic)
    (restrict : Pic →+ Intersection) (overlapPull : Global →+ Intersection)
    (diagPull : localPull bundle = poincare)
    (baseChange : restrict.comp localPull = overlapPull) :
    restrict ((2*N) • other) = overlapPull (N • bundle) ∧
    ∀ x : HilbertFibre h b, (principal (multiple a ha z hz x (2*N))).val = x.val ≫ φ := by
  obtain ⟨power, hyperplane⟩ := hilbert1127_hyperplane h d a ha z hz N φ b theta other
    poincare invPull doublePull symmTheta symmOther translation principal rep repOther
    picZero diagonal doubling mulCompat readback
  refine ⟨?_, hyperplane⟩
  rw [← power, ← diagPull, ← map_nsmul localPull, ← baseChange]
  rfl

theorem hilbert1127_overlap_glue473 {Global P Q R : Type*}
    [AddCommGroup Global] [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R]
    (N : ℕ) (bundle : Global) (left : P) (right : Q)
    (a : P →+ R) (b : Q →+ R) (common : Global →+ R)
    (ha : a ((2*N) • left) = common (N • bundle))
    (hb : b ((2*N) • right) = common (N • bundle)) :
    a ((2*N) • left) = b ((2*N) • right) := ha.trans hb.symm
#print axioms hilbert1127_overlap_restriction473
end Q473Plus.Effect.Payload
