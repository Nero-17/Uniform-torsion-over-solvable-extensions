import s11_2832_ray_prime_rebuild
import s11_b2856_ray_locus_rebuild
import Q473Plus.Effect.ProperCut

namespace Q473.ChartPoint2856
open CategoryTheory AlgebraicGeometry MvPolynomial Q473Plus.Effect.Payload
open RayPrimeRebuild2832 (genericVariety genericVariety_mem)
open RayLocus2856Rebuild (rayPoint)
open Point2856Rebuild (pointIdeal mem_form)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {k : Type} [Field k] {n : ℕ} {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective (Fin (n+1))) (j : live g)

def variety : AuxClosed2856.ProjVariety k where
  M := (genericVariety π g j).M
  ideal := (genericVariety π g j).ideal
  isPrime := (genericVariety π g j).isPrime
  homogeneous := (genericVariety π g j).homogeneous
  relevant := (genericVariety π g j).relevant

theorem chartPoint (l : live g) (y : Spec (CommRingCat.of k) ⟶ Y)
    (hy : y ≫ π = 𝟙 _) (hv : ⊤ ≤ y ⁻¹ᵁ projectiveOpen g l) :
    letI := (baseRing π (projectiveOpen g l)).toAlgebra
    let x := fun i => chartScalar y hv (allRatio g i l)
    x l.val = 1 ∧
      ∃ hx : (variety π g j).IsPoint x, ∀ (G : MvPolynomial (Fin (n+1)) k) (e : ℕ),
        G.IsHomogeneous e →
        (rayPoint (variety π g j) ⟨x,hx⟩ ∈ (variety π g j).locus G ↔
          chartScalar y hv (aeval (fun i => allRatio g i l) G) = 0) := by
  letI := (baseRing π (projectiveOpen g l)).toAlgebra
  intro x
  have one : x l.val = 1 := by
    change chartScalar y hv (allRatio g l.val l) = 1
    rw [all_ratio_self]
    simp [chartScalar]
  let φ : Γ(Y, projectiveOpen g l) →ₐ[k] k :=
    { toRingHom := (y.appLE (projectiveOpen g l) ⊤ hv ≫
        (Scheme.ΓSpecIso (.of k)).hom).hom
      commutes' := fun a => chart_base_value π y hy hv a }
  have ev (p : MvPolynomial (Fin (n+1)) k) :
      φ (aeval (fun i => allRatio g i l) p) = aeval x p :=
    comp_aeval_apply (fun i => allRatio g i l) φ p
  have hx : (variety π g j).IsPoint x := by
    constructor
    · intro h
      exact one_ne_zero (one.symm.trans (congrFun h l.val))
    · intro p hp
      have van := (genericVariety_mem π g j p).mp hp
      have decomp : p = ∑ d ∈ Finset.range (p.totalDegree + 1),
          homogeneousComponent d p := (sum_homogeneousComponent p).symm
      rw [decomp, map_sum]
      apply Finset.sum_eq_zero
      intro d _
      have step := (ev (homogeneousComponent d (p : MvPolynomial (Fin (n+1)) k))).symm
      exact step.trans ((congrArg φ (van d l)).trans (map_zero φ))
  refine ⟨one, hx, ?_⟩
  intro G e hG
  change G ∈ pointIdeal x ↔ φ (aeval (fun i => allRatio g i l) G) = 0
  rw [ev]
  exact mem_form x hG

#print axioms variety
#print axioms chartPoint
#print axioms genericVariety
#print axioms genericVariety_mem
#print axioms RayPrimeRebuild2832.ProjVariety
#print axioms RayPrimeRebuild2832.ProjVariety.M
#print axioms RayPrimeRebuild2832.ProjVariety.ideal
#print axioms RayPrimeRebuild2832.ProjVariety.isPrime
#print axioms RayPrimeRebuild2832.ProjVariety.homogeneous
#print axioms RayPrimeRebuild2832.ProjVariety.relevant
#print axioms AuxClosed2856.ProjVariety
#print axioms AuxClosed2856.ProjVariety.mk
#print axioms AuxClosed2856.ProjVariety.M
#print axioms AuxClosed2856.ProjVariety.ideal
#print axioms AuxClosed2856.ProjVariety.IsPoint
#print axioms AuxClosed2856.ProjVariety.CoordRing
#print axioms AuxClosed2856.ProjVariety.Space
#print axioms AuxClosed2856.ProjVariety.locus
#print axioms rayPoint
#print axioms pointIdeal
#print axioms mem_form
#print axioms projective
#print axioms live
#print axioms projectiveOpen
#print axioms allRatio
#print axioms all_ratio_self
#print axioms chartScalar
#print axioms chart_base_value
#print axioms baseRing
#print axioms comp_aeval_apply
#print axioms sum_homogeneousComponent

end
end Q473.ChartPoint2856
