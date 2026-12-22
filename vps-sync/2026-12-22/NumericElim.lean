import ExactJoin
import NumericGrid
import NumericChart
import NumericPolynomial

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily

theorem numericElim {K L I : Type} [Field K] [NumberField K] [DecidableEq K]
    [Field L] [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {T B : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    (chart : ∀ i, (J i → L) → T) (pts : ∀ i, Set (J i → L))
    (p : ∀ i, J i → Polynomial L)
    (nz : ∀ i k, p i k ≠ 0)
    (roots : ∀ i x, x ∈ pts i → ∀ k, (p i k).IsRoot (x k))
    (answer : ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∈ Z) ∧
      ∀ z ∈ Z, ∃ i, ∃ x ∈ pts i, chart i x = z)) :
    ExactAnswer t ref (fun Z => Z.Finite ∧ Z.ncard ≤ (∑ i, ∏ k, (p i k).natDegree) ∧
      Degree.familyBound (wholeCurveProduct t s) (∑ i, ∏ k, (p i k).natDegree)) := by
  obtain ⟨R,ring,dom,algebra,j,imm,r,base,cl,miss,cover,charts⟩ := answer
  have grid := fun i => numericGrid (p i) (nz i) (pts i) (roots i)
  obtain ⟨fin,bd⟩ := numericChartPoints _ chart pts charts
    (fun i => ∏ k, (p i k).natDegree) (fun i => (grid i).1) (fun i => (grid i).2)
  exact ⟨R,ring,dom,algebra,j,imm,r,base,fin,bd,
    whole_curve_product_bound t s dim _ cl ⟨_,miss⟩ cover bd⟩

end Q473Plus.Effect.Payload
