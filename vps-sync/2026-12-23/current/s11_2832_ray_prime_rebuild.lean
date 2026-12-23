import Q473Plus.Effect.ProjectiveFieldEnum
import Mathlib

namespace Q473.RayPrimeRebuild2832
open CategoryTheory AlgebraicGeometry MvPolynomial Q473Plus.Effect.Payload
noncomputable section

/-- Field-for-field copy of the frozen SchemeSetting.ProjVariety interface. -/
structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

#print axioms ProjVariety
#print axioms ProjVariety.mk

variable {k : Type} [Field k] {n : ℕ} {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective (Fin (n+1))) (j : live g)

def genericRay :
    letI := baseField π
    MvPolynomial (Fin (n+1)) k →ₐ[k] Polynomial Y.functionField :=
  letI := baseField π
  aeval fun i => Polynomial.C (genericRatios g j i) * Polynomial.X

#print axioms genericRay

theorem genericRay_X (i : Fin (n+1)) :
    letI := baseField π
    genericRay π g j (X i) = Polynomial.C (genericRatios g j i) * Polynomial.X := by
  letI := baseField π
  simp only [genericRay, aeval_X]

#print axioms genericRay_X

def genericIdeal : Ideal (MvPolynomial (Fin (n+1)) k) :=
  letI := baseField π
  RingHom.ker (genericRay π g j).toRingHom

#print axioms genericIdeal

theorem genericIdeal_prime : (genericIdeal π g j).IsPrime := by
  letI := baseField π
  exact RingHom.ker_isPrime (genericRay π g j).toRingHom

#print axioms genericIdeal_prime

theorem genericRay_monomial (a : Fin (n+1) →₀ ℕ) (r : k) :
    letI := baseField π
    genericRay π g j (monomial a r) =
      Polynomial.C (aeval (genericRatios g j) (monomial a r)) * Polynomial.X ^ a.degree := by
  letI := baseField π
  simp only [genericRay, aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul,
    map_prod, map_pow, Finsupp.degree_apply, mul_assoc]

#print axioms genericRay_monomial

theorem genericRay_coeff (p : MvPolynomial (Fin (n+1)) k) (d : ℕ) :
    letI := baseField π
    (genericRay π g j p).coeff d =
      aeval (genericRatios g j) (homogeneousComponent d p) := by
  letI := baseField π
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial a r =>
    rw [genericRay_monomial, Polynomial.coeff_C_mul_X_pow,
      homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
    split_ifs <;> simp

#print axioms genericRay_coeff

theorem genericIdeal_iff (p : MvPolynomial (Fin (n+1)) k) :
    letI := baseField π
    p ∈ genericIdeal π g j ↔
      ∀ d, aeval (genericRatios g j) (homogeneousComponent d p) = 0 := by
  letI := baseField π
  change genericRay π g j p = 0 ↔ _
  constructor
  · intro h d
    rw [← genericRay_coeff π g j p d, h, Polynomial.coeff_zero]
  · intro h
    exact Polynomial.ext fun d => by rw [genericRay_coeff, h, Polynomial.coeff_zero]

#print axioms genericIdeal_iff

theorem genericIdeal_homogeneous_iff {p : MvPolynomial (Fin (n+1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    letI := baseField π
    p ∈ genericIdeal π g j ↔ aeval (genericRatios g j) p = 0 := by
  letI := baseField π
  rw [genericIdeal_iff]
  constructor
  · intro h
    simpa only [homogeneousComponent_eq_self hp] using h d
  · intro h m
    rw [homogeneousComponent_of_mem hp]
    split_ifs <;> simp only [h, map_zero]

#print axioms genericIdeal_homogeneous_iff

theorem genericIdeal_homogeneous (p : MvPolynomial (Fin (n+1)) k)
    (hp : p ∈ genericIdeal π g j) (d : ℕ) :
    homogeneousComponent d p ∈ genericIdeal π g j := by
  letI := baseField π
  exact (genericIdeal_homogeneous_iff π g j (homogeneousComponent_isHomogeneous d p)).mpr
    ((genericIdeal_iff π g j p).mp hp d)

#print axioms genericIdeal_homogeneous

theorem genericIdeal_relevant : X j.val ∉ genericIdeal π g j := by
  letI := baseField π
  change genericRay π g j (X j.val) ≠ 0
  have h : genericRatios g j j.val = 1 := by
    unfold genericRatios
    rw [all_ratio_self, map_one]
  rw [genericRay_X, h, map_one, one_mul]
  exact Polynomial.X_ne_zero

#print axioms genericIdeal_relevant

def genericVariety : ProjVariety k where
  M := n
  ideal := genericIdeal π g j
  isPrime := genericIdeal_prime π g j
  homogeneous := genericIdeal_homogeneous π g j
  relevant := ⟨j.val, genericIdeal_relevant π g j⟩

#print axioms genericVariety

theorem genericIdeal_chart {p : MvPolynomial (Fin (n+1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    letI := (baseRing π (projectiveOpen g j)).toAlgebra
    p ∈ genericIdeal π g j ↔ aeval (fun i => allRatio g i j) p = 0 := by
  letI := baseField π
  letI : Nonempty (projectiveOpen g j) := j.property
  letI := (baseRing π (projectiveOpen g j)).toAlgebra
  let e := chartEmbedding π (projectiveOpen g j)
  have he : Function.Injective e := Y.germToFunctionField_injective _
  have h : e (aeval (fun i => allRatio g i j) p) = aeval (genericRatios g j) p :=
    comp_aeval_apply (fun i => allRatio g i j) e p
  rw [genericIdeal_homogeneous_iff π g j hp, ← h]
  constructor
  · intro hz
    exact he (hz.trans (map_zero e).symm)
  · intro hz
    rw [hz, map_zero]

#print axioms genericIdeal_chart

theorem change_ratios (l : live g) :
    genericRatios g l = genericRatios g l j.val • genericRatios g j := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have h := congrArg (g.stalkMap (genericPoint Y)) (ratio_mul (g (genericPoint Y))
    i j.val l.val (live_point g j) (live_point g l))
  erw [map_mul,g.germ_stalkMap_apply,g.germ_stalkMap_apply,g.germ_stalkMap_apply] at h
  exact h.symm

#print axioms change_ratios

theorem scale_eval {p : MvPolynomial (Fin (n+1)) k} {d : ℕ} (hp : p.IsHomogeneous d)
    (l : live g) :
    letI := baseField π
    aeval (genericRatios g l) p =
      genericRatios g l j.val ^ d * aeval (genericRatios g j) p := by
  letI := baseField π
  have h := (hp.map (algebraMap k Y.functionField)).aeval_smul
    (genericRatios g l j.val) (genericRatios g j)
  rw [← change_ratios g j l] at h
  have base_eval (v : Fin (n+1) → Y.functionField)
      (q : MvPolynomial (Fin (n+1)) k) :
      MvPolynomial.eval v (MvPolynomial.map (algebraMap k Y.functionField) q) =
        aeval v q := by
    induction q using MvPolynomial.induction_on
    · simp only [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.aeval_C]
    · rename_i a b ha hb
      rw [map_add, map_add, map_add, ha, hb]
    · rename_i a i ha
      rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X,
        MvPolynomial.aeval_X, ha]
  simp only [aeval_eq_eval, smul_eq_mul] at h
  rw [base_eval, base_eval] at h
  exact h

#print axioms scale_eval

theorem genericIdeal_allCharts {p : MvPolynomial (Fin (n+1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    p ∈ genericIdeal π g j ↔ ∀ l : live g,
      letI := (baseRing π (projectiveOpen g l)).toAlgebra
      aeval (fun i => allRatio g i l) p = 0 := by
  letI := baseField π
  constructor
  · intro h l
    apply (genericIdeal_chart π g l hp).mp
    apply (genericIdeal_homogeneous_iff π g l hp).mpr
    rw [scale_eval π g j hp l, (genericIdeal_homogeneous_iff π g j hp).mp h, mul_zero]
  · intro h
    exact (genericIdeal_chart π g j hp).mpr (h j)

#print axioms genericIdeal_allCharts

theorem genericVariety_mem (p : MvPolynomial (Fin (n+1)) k) :
    p ∈ (genericVariety π g j).ideal ↔ ∀ d : ℕ, ∀ l : live g,
      letI := (baseRing π (projectiveOpen g l)).toAlgebra
      aeval (fun i => allRatio g i l) (homogeneousComponent d p) = 0 := by
  letI := baseField π
  change p ∈ genericIdeal π g j ↔ _
  rw [genericIdeal_iff π g j p]
  apply forall_congr'
  intro d
  exact (genericIdeal_homogeneous_iff π g j (homogeneousComponent_isHomogeneous d p)).symm.trans
    (genericIdeal_allCharts π g j (homogeneousComponent_isHomogeneous d p))

#print axioms genericVariety_mem
end
end Q473.RayPrimeRebuild2832
