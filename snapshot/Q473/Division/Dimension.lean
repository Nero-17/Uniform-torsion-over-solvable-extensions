import Q473.Division.GeometryInputs
import Q473.Variety.Exact

/-! # Comparing dimensions using one torsion level -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.Main

namespace Q473.Division

/-- On the (n+1)-torsion, the retraction followed by the original map
recovers the point up to sign. -/
theorem division_card_le_of_retraction {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (r : Y →+ X) (n : ℕ) (hret : ∀ x, r (f x) = n • x)
    [Finite ↥(division Y (n+1))] :
    Nat.card ↥(division X (n+1)) ≤ Nat.card ↥(division Y (n+1)) := by
  let F : ↥(division X (n+1)) → ↥(division Y (n+1)) :=
    fun x => ⟨f x.val, by
      change (n+1) • f x.val = 0
      rw [← map_nsmul, show (n+1) • x.val = 0 from x.property, map_zero]⟩
  apply Nat.card_le_card_of_injective F
  intro x y h
  have same : f x.val = f y.val := congrArg Subtype.val h
  have hx : (n+1) • x.val = 0 := x.property
  have hy : (n+1) • y.val = 0 := y.property
  rw [add_smul, one_smul, ← hret, same, hret] at hx
  rw [add_smul, one_smul] at hy
  exact Subtype.ext (add_left_cancel (hx.trans hy.symm))

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem dim_le_of_retraction
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (B : AbelianVariety (AlgebraicClosure K))
    (j : AlgebraicClosure (AlgebraicClosure K) →+* ℂ)
    (t : B.ComplexPoints j ≃+ (Fin (2 * B.dim) → Additive Circle))
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points)
    (r : A.Points →+ B.sections (CMBasePoint (AlgebraicClosure K)))
    (n : ℕ) (hn : 0 < n) (hret : ∀ x, r (f x) = n • x) : B.dim ≤ A.dim := by
  obtain ⟨hfin, ha⟩ := A.division_card_eq ι e (n+1) (Nat.succ_pos n)
  have hb := (B.division_card_eq j t (n+1) (Nat.succ_pos n)).2
  let F := f.comp B.closedBaseEquiv.symm.toAddMonoidHom
  let R := B.closedBaseEquiv.toAddMonoidHom.comp r
  have hr : ∀ x, R (F x) = n • x := by
    intro x
    change B.closedBaseEquiv (r (f (B.closedBaseEquiv.symm x))) = n • x
    rw [hret, map_nsmul, AddEquiv.apply_symm_apply]
  have h := division_card_le_of_retraction F R n hr
  rw [ha, hb] at h
  have hdim := (Nat.pow_le_pow_iff_right (show 1 < n + 1 by omega)).mp h
  omega

end Q473.Division
