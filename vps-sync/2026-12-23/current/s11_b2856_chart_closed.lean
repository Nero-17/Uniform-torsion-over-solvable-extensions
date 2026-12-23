import s11_2832_ray_prime_rebuild
import s11_b2856_ray_locus_rebuild
import Q473Plus.Effect.AffineValue

namespace Q473.ChartClosed2856
open CategoryTheory AlgebraicGeometry MvPolynomial Q473Plus.Effect.Payload
open Q473.RayPrimeRebuild2832
noncomputable section

variable {k : Type} [Field k] {n : ℕ} {Y : Scheme.{0}}
    (π : Y ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ projective (Fin (n+1)))
    (G : MvPolynomial (Fin (n+1)) k)

def chartForm (i : live g) : Γ(Y,projectiveOpen g i) :=
  letI := (baseRing π (projectiveOpen g i)).toAlgebra
  aeval (fun l => allRatio g l i) G

def chartZero : Set Y :=
  (⋃ i : live g, (Y.basicOpen (chartForm π g G i) : Set Y))ᶜ

theorem scalar_zero (y : Spec (CommRingCat.of k) ⟶ Y) {V : Y.Opens}
    (hv : ⊤ ≤ y ⁻¹ᵁ V) (s : Γ(Y,V)) :
    y (IsLocalRing.closedPoint k) ∉ Y.basicOpen s ↔ chartScalar y hv s = 0 := by
  have he : y ⁻¹ᵁ Y.basicOpen s = PrimeSpectrum.basicOpen (chartScalar y hv s) := by
    unfold chartScalar
    rw [Scheme.preimage_basicOpen, ← basicOpen_eq_of_affine']
    unfold Scheme.Hom.appLE
    rw [ConcreteCategory.comp_apply, Scheme.basicOpen_res]
    simp
  constructor
  · intro hn
    by_contra h
    have hu := isUnit_iff_ne_zero.mpr h
    have ht : ⊤ ≤ y ⁻¹ᵁ Y.basicOpen s := by
      rw [he]
      intro z _
      exact fun hz => z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu)
    exact hn (ht (show IsLocalRing.closedPoint k ∈
      (⊤ : (Spec (CommRingCat.of k)).Opens) from trivial))
  · intro h hit
    rw [h, PrimeSpectrum.basicOpen_zero] at he
    exact (show IsLocalRing.closedPoint k ∈ (⊥ : (Spec (CommRingCat.of k)).Opens)
      from he.le hit)

theorem chartZero_point (y : Spec (CommRingCat.of k) ⟶ Y) :
    y (IsLocalRing.closedPoint k) ∈ chartZero π g G ↔
      ∀ i : live g, ∀ hv : ⊤ ≤ y ⁻¹ᵁ projectiveOpen g i,
        chartScalar y hv (chartForm π g G i) = 0 := by
  constructor
  · intro h i hv
    apply (scalar_zero y hv _).mp
    exact fun hit => h (Set.mem_iUnion.mpr ⟨i, hit⟩)
  · intro h hit
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hit
    have hv : ⊤ ≤ y ⁻¹ᵁ projectiveOpen g i := by
      intro x _
      rw [Subsingleton.elim x (IsLocalRing.closedPoint k)]
      exact Y.basicOpen_le (chartForm π g G i) hi
    exact (scalar_zero y hv _).mpr (h i hv) hi

theorem chart_closed [IsIntegral Y] (j : live g) {e : ℕ} (hg : G.IsHomogeneous e)
    (hout : G ∉ genericIdeal π g j) :
    IsClosed (chartZero π g G) ∧ genericPoint Y ∉ chartZero π g G ∧
    chartZero π g G ≠ Set.univ ∧
    ∀ y : Spec (CommRingCat.of k) ⟶ Y,
      y (IsLocalRing.closedPoint k) ∈ chartZero π g G ↔
        ∀ i : live g, ∀ hv : ⊤ ≤ y ⁻¹ᵁ projectiveOpen g i,
          chartScalar y hv (chartForm π g G i) = 0 := by
  letI : Nonempty (projectiveOpen g j) := j.property
  have nz : chartForm π g G j ≠ 0 :=
    fun hz => hout ((genericIdeal_chart π g j hg).mpr hz)
  have hit : genericPoint Y ∈ Y.basicOpen (chartForm π g G j) := by
    apply (Y.mem_basicOpen _ _ (live_point g j)).mpr
    change IsUnit (Y.germToFunctionField (projectiveOpen g j)
      (chartForm π g G j) : Y.functionField)
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply nz
    apply Y.germToFunctionField_injective (projectiveOpen g j)
    rw [map_zero]
    exact hz
  have out : genericPoint Y ∉ chartZero π g G :=
    fun h => h (Set.mem_iUnion.mpr ⟨j,hit⟩)
  refine ⟨(isOpen_iUnion fun i => (Y.basicOpen (chartForm π g G i)).isOpen).isClosed_compl,
    out, ?_, chartZero_point π g G⟩
  intro eq
  apply out
  rw [eq]
  trivial

#print axioms projective
#print axioms live
#print axioms projectiveOpen
#print axioms allRatio
#print axioms baseRing
#print axioms chartScalar
#print axioms live_point
#print axioms genericIdeal
#print axioms genericIdeal_chart
#print axioms chartForm
#print axioms chartZero
#print axioms scalar_zero
#print axioms chartZero_point
#print axioms chart_closed
end
end Q473.ChartClosed2856
