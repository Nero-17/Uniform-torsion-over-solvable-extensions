import Q473Plus.Effect.ProjectiveFieldEnum
import s11_b2856_aux_point
import s11_bx2809_1

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q473.Point2856
open BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting
noncomputable section
set_option maxHeartbeats 1600000
variable {k : Type} [Field k] {n : ℕ} {Y : Scheme.{0}} [IsIntegral Y]
  (π : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective (Fin (n+1))) (j : live g)
local notation "P" => MvPolynomial (Fin (n+1)) k

private def scalarRay {L : Type} [Field L] [Algebra k L]
    (x : Fin (n+1) → L) : P →ₐ[k] Polynomial L :=
  ((Q473.Point2856.ray x).restrictScalars k).comp
    (MvPolynomial.mapAlgHom (Algebra.ofId k L))

def genericRay (π : Y ⟶ Spec (CommRingCat.of k))
    (g : Y ⟶ projective (Fin (n+1))) (j : live g) :
    letI := baseField π
    P →ₐ[k] Polynomial Y.functionField := by
  letI := baseField π
  exact scalarRay (k := k) (genericRatios g j)

theorem genericRay_X (i : Fin (n+1)) :
    genericRay π g j (X i) = Polynomial.C (genericRatios g j i) * Polynomial.X := by
  letI := baseField π
  change ray (genericRatios g j) (MvPolynomial.map (algebraMap k Y.functionField) (X i)) = _
  rw [map_X, ray_X, Polynomial.smul_eq_C_mul]

def genericIdeal (π : Y ⟶ Spec (CommRingCat.of k))
    (g : Y ⟶ projective (Fin (n+1))) (j : live g) : Ideal P :=
  letI := baseField π
  RingHom.ker (genericRay π g j)

theorem genericIdeal_coeff (p : P) (d : ℕ) :
    letI := baseField π
    (genericRay π g j p).coeff d = aeval (genericRatios g j) (homogeneousComponent d p) := by
  letI := baseField π
  change (ray (genericRatios g j) (MvPolynomial.map (algebraMap k Y.functionField) p)).coeff d = _
  have he : homogeneousComponent d (MvPolynomial.map (algebraMap k Y.functionField) p) =
      MvPolynomial.map (algebraMap k Y.functionField) (homogeneousComponent d p) := by
    ext m
    simp only [coeff_homogeneousComponent, coeff_map]
    split <;> simp
  rw [ray_coeff, he, aeval_map_algebraMap]

theorem genericIdeal_form {p : P} {d : ℕ} (hp : p.IsHomogeneous d) :
    letI := baseField π
    p ∈ genericIdeal π g j ↔ aeval (genericRatios g j) p = 0 := by
  letI := baseField π
  change MvPolynomial.map (algebraMap k Y.functionField) p ∈
    pointIdeal (genericRatios g j) ↔ _
  rw [mem_form _ (hp.map _), aeval_map_algebraMap]

theorem genericIdeal_homogeneous (p : P) (hp : p ∈ genericIdeal π g j) (d : ℕ) :
    homogeneousComponent d p ∈ genericIdeal π g j := by
  letI := baseField π
  change genericRay π g j p = 0 at hp
  rw [genericIdeal_form π g j (homogeneousComponent_isHomogeneous d p),
    ← genericIdeal_coeff, hp, Polynomial.coeff_zero]

theorem genericIdeal_relevant : X j.val ∉ genericIdeal π g j := by
  letI := baseField π
  rw [genericIdeal_form π g j (isHomogeneous_X k j.val), aeval_X]
  exact (ratioGeneric_unit g j j).ne_zero

def genericVariety : ProjVariety k where
  M := n
  ideal := genericIdeal π g j
  isPrime := by
    letI := baseField π
    exact RingHom.ker_isPrime (genericRay π g j)
  homogeneous := genericIdeal_homogeneous π g j
  relevant := ⟨j.val, genericIdeal_relevant π g j⟩

def vanishesOnChart (p : P) : Prop :=
  letI := (baseRing π (projectiveOpen g j)).toAlgebra
  aeval (fun i => allRatio g i j) p = 0

/-- The generic germ detects vanishing on the entire nonempty chart. -/
theorem genericIdeal_chart {p : P} {d : ℕ} (hp : p.IsHomogeneous d) :
    p ∈ genericIdeal π g j ↔ vanishesOnChart π g j p := by
  letI := baseField π
  letI := (baseRing π (projectiveOpen g j)).toAlgebra
  letI : Nonempty (projectiveOpen g j) := j.property
  let f := chartEmbedding π (projectiveOpen g j)
  have hf : Function.Injective f := Y.germToFunctionField_injective _
  have he : f.comp (aeval (R := k) (fun i => allRatio g i j)) =
      aeval (R := k) (genericRatios g j) := by
    ext i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  rw [genericIdeal_form π g j hp, ← he, AlgHom.comp_apply, ← map_zero f]
  exact hf.eq_iff

theorem genericIdeal_allCharts {p : P} {d : ℕ} (hp : p.IsHomogeneous d) :
    p ∈ genericIdeal π g j ↔ ∀ l : live g, vanishesOnChart π g l p := by
  letI := baseField π
  refine ⟨fun h l => ?_, fun h => (genericIdeal_chart π g j hp).mpr (h j)⟩
  apply (genericIdeal_chart π g l hp).mp
  rw [genericIdeal_form π g l hp]
  have hz := (genericIdeal_form π g j hp).mp h
  have he : genericRatios g l = genericRatios g l j.val • genericRatios g j := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    have ht := congrArg (g.stalkMap (genericPoint Y)) (ratio_mul (g (genericPoint Y))
      i j.val l.val (live_point g j) (live_point g l))
    erw [map_mul, g.germ_stalkMap_apply, g.germ_stalkMap_apply, g.germ_stalkMap_apply] at ht
    exact ht.symm
  have hs := (hp.map (algebraMap k Y.functionField)).aeval_smul
    (genericRatios g l j.val) (genericRatios g j)
  rw [aeval_map_algebraMap, aeval_map_algebraMap, hz, smul_zero] at hs
  rw [he]
  exact hs

/-- The original homogeneous vanishing conditions, degree by degree. -/
theorem genericVariety_mem (p : P) :
    p ∈ (genericVariety π g j).ideal ↔
      ∀ d : ℕ, ∀ l : live g, vanishesOnChart π g l (homogeneousComponent d p) := by
  letI := baseField π
  change p ∈ genericIdeal π g j ↔ _
  constructor
  · intro hp d
    exact (genericIdeal_allCharts π g j (homogeneousComponent_isHomogeneous d p)).mp
      (genericIdeal_homogeneous π g j p hp d)
  · intro h
    change genericRay π g j p = 0
    apply Polynomial.ext
    intro d
    rw [genericIdeal_coeff, Polynomial.coeff_zero]
    exact (genericIdeal_form π g j (homogeneousComponent_isHomogeneous d p)).mp
      ((genericIdeal_chart π g j (homogeneousComponent_isHomogeneous d p)).mpr (h d j))

end
end Q473Plus.Effect.Payload
