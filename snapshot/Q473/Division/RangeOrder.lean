import Q473.Variety.ClosedBase
import Q473.Variety.Exact

noncomputable section
open Q473.Variety Q473.Main

namespace Q473.Division

/-- A point of order n*d upstairs yields a point of order d in the image,
even when n and d have a common prime factor. -/
theorem exists_addOrderOf_range_of_multiple {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (r : Y →+ X) (n : ℕ) (hn : 0 < n) (hret : ∀ x, r (f x) = n • x)
    (d : ℕ) (hd : 0 < d) (x : X) (hx : addOrderOf x = n * d) :
    ∃ y : f.range, addOrderOf y = d := by
  let y : f.range := ⟨f x, x, rfl⟩
  have hy : addOrderOf y ∣ n * d := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply Subtype.ext
    change (n * d) • f x = 0
    rw [← map_nsmul, addOrderOf_dvd_iff_nsmul_eq_zero.mp hx.dvd, map_zero]
  have hdiv : d ∣ addOrderOf y := by
    have hz : addOrderOf y • y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
    have hf : addOrderOf y • f x = 0 := congrArg Subtype.val hz
    have hr := congrArg r hf
    rw [map_nsmul, hret, map_zero, ← mul_smul, Nat.mul_comm] at hr
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hr
    rw [hx] at h
    exact Nat.dvd_of_mul_dvd_mul_left hn h
  have hpos := Nat.pos_of_dvd_of_pos hy (Nat.mul_pos hn hd)
  refine ⟨(addOrderOf y / d) • y, ?_⟩
  rw [addOrderOf_nsmul' _ (Nat.div_pos (Nat.le_of_dvd hpos hdiv) hd).ne',
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdiv), Nat.div_div_self hdiv hpos.ne']

/-- A single coordinate of the constant vector 1 detects its full order. -/
theorem exists_addOrderOf_closedBase {F : Type} [Field F] [IsAlgClosed F]
    (B : AbelianVariety F) (hB : 0 < B.dim) (j : AlgebraicClosure F →+* ℂ)
    (t : B.ComplexPoints j ≃+ (Fin (2 * B.dim) → Additive Circle))
    (d : ℕ) (hd : 0 < d) :
    ∃ x : B.sections (CMBasePoint F), addOrderOf x = d := by
  let x := (B.divisionEquiv j t d hd).symm (fun _ => 1)
  refine ⟨B.closedBaseEquiv.symm x.val, ?_⟩
  refine (addOrderOf_injective B.closedBaseEquiv.symm.toAddMonoidHom
    B.closedBaseEquiv.symm.injective x.val).trans ?_
  have hx : addOrderOf x.val = addOrderOf x :=
    addOrderOf_injective (division B.Points d).subtype Subtype.val_injective x
  have hkill : d • x.val = 0 := x.property
  refine Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill) ?_
  rw [hx]
  have hz : addOrderOf x • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
  have he := congrArg (B.divisionEquiv j t d hd) hz
  have heq : B.divisionEquiv j t d hd x = fun _ => 1 :=
    (B.divisionEquiv j t d hd).apply_symm_apply _
  rw [map_nsmul, heq, map_zero] at he
  have hi : addOrderOf x • (1 : ZMod d) = 0 :=
    congrFun he ⟨0, Nat.mul_pos (by decide) hB⟩
  rwa [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hi

/-- On a positive-dimensional source a retraction up to a positive multiple
forces exact prime-power orders in the image at every level. -/
theorem exists_addOrderOf_range_retraction {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (B : AbelianVariety (AlgebraicClosure K)) (hB : 0 < B.dim)
    (j : AlgebraicClosure (AlgebraicClosure K) →+* ℂ)
    (t : B.ComplexPoints j ≃+ (Fin (2 * B.dim) → Additive Circle))
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points)
    (r : A.Points →+ B.sections (CMBasePoint (AlgebraicClosure K)))
    (n : ℕ) (hn : 0 < n) (hret : ∀ x, r (f x) = n • x)
    (p m : ℕ) [Fact p.Prime] : ∃ x : f.range, addOrderOf x = p ^ m := by
  have hp := pow_pos (Fact.out : p.Prime).pos m
  obtain ⟨x, hx⟩ := exists_addOrderOf_closedBase B hB j t (n * p ^ m) (Nat.mul_pos hn hp)
  exact exists_addOrderOf_range_of_multiple f r n hn hret (p ^ m) hp x hx

end Q473.Division
