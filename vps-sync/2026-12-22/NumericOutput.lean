import NumericFinite
import NumericIdeal

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily

variable {K L I : Type} [Field K] [Field L] [Algebra K L]
  [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

def numericDegree (p : ∀ i, J i → Polynomial K) : ℕ :=
  ∑ i, ∏ k, (p i k).natDegree

def NumericCert (A : ∀ i, Set (MvPolynomial (J i) K))
    (p : ∀ i, J i → Polynomial K) : Prop :=
  (∀ i k, p i k ≠ 0) ∧ ∀ i k, Polynomial.aeval
    (MvPolynomial.X k : MvPolynomial (J i) K) (p i k) ∈ Ideal.span (A i)

def NumericCover {T : Type} (Z : Set T) (chart : ∀ i, (J i → L) → T)
    (A : ∀ i, Set (MvPolynomial (J i) K)) : Prop :=
  (∀ i, Nonempty (↥(PrimeSpectrum.zeroLocus
    (Ideal.span (A i) : Set (MvPolynomial (J i) K))) ↪ Z)) ∧
  ∀ z ∈ Z, ∃ i, ∃ x : J i → L, (∀ f ∈ A i, MvPolynomial.aeval x f = 0) ∧ chart i x = z

theorem NumericCover.complete {T : Type} {Z : Set T} {chart : ∀ i, (J i → L) → T}
    {A : ∀ i, Set (MvPolynomial (J i) K)} (cover : NumericCover Z chart A)
    (fin : Z.Finite) : ∃ p, NumericCert A p := by
  have each := fun i => numericFiniteEliminants Z fin (A i)
    (cover.1 i).some (cover.1 i).some.injective
  choose p hp he using each
  exact ⟨p,hp,he⟩

variable [NumberField K] [DecidableEq K] {T B : Scheme.{0}} [IsIntegral T]

theorem numericOutput (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    (chart : ∀ i, (J i → L) → T) (A : ∀ i, Set (MvPolynomial (J i) K))
    (answer : ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∈ Z) ∧ NumericCover Z chart A)) :
    (∃ p, NumericCert A p) ∧
    ∀ p, NumericCert A p → ExactAnswer t ref (fun Z => Z.Finite ∧
      Z.ncard ≤ numericDegree p ∧ Degree.familyBound (wholeCurveProduct t s) (numericDegree p)) := by
  obtain ⟨R,ring,dom,algebra,j,imm,r,base,cl,miss,cover,charts⟩ := answer
  refine ⟨charts.complete (curve_closed_finite t dim _ cl ⟨_,miss⟩),?_⟩
  intro p cert
  exact numericIdealCount t s ref dim chart A p cert.1 cert.2
    ⟨R,ring,dom,algebra,j,imm,r,base,cl,miss,cover,charts.2⟩

end Q473Plus.Effect.Payload
