import NumericElim

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily

theorem numericIdealRoot {K L J : Type} [Field K] [Field L] [Algebra K L]
    (A : Set (MvPolynomial J K)) (p : Polynomial K) (k : J)
    (cert : Polynomial.aeval (MvPolynomial.X k : MvPolynomial J K) p ∈ Ideal.span A)
    (x : J → L) (hx : ∀ f ∈ A, MvPolynomial.aeval x f = 0) :
    (p.map (algebraMap K L)).IsRoot (x k) := by
  have sub : Ideal.span A ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom :=
    Ideal.span_le.mpr (fun f hf => hx f hf)
  have h := sub cert
  change MvPolynomial.aeval x (Polynomial.aeval (MvPolynomial.X k) p) = 0 at h
  have eq : (MvPolynomial.aeval x).comp
      (Polynomial.aeval (MvPolynomial.X k : MvPolynomial J K)) =
      Polynomial.aeval (x k) := by
    ext
    simp
  change ((MvPolynomial.aeval x).comp
      (Polynomial.aeval (MvPolynomial.X k : MvPolynomial J K))) p = 0 at h
  rw [eq] at h
  simpa only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using h

theorem numericIdealCount {K L I : Type} [Field K] [NumberField K] [DecidableEq K]
    [Field L] [Algebra K L] [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {T B : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    (chart : ∀ i, (J i → L) → T) (A : ∀ i, Set (MvPolynomial (J i) K))
    (p : ∀ i, J i → Polynomial K) (nz : ∀ i k, p i k ≠ 0)
    (cert : ∀ i k, Polynomial.aeval (MvPolynomial.X k : MvPolynomial (J i) K)
      (p i k) ∈ Ideal.span (A i))
    (answer : ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∈ Z) ∧
      ∀ z ∈ Z, ∃ i, ∃ x : J i → L, (∀ f ∈ A i, MvPolynomial.aeval x f = 0) ∧ chart i x = z)) :
    ExactAnswer t ref (fun Z => Z.Finite ∧ Z.ncard ≤ (∑ i, ∏ k, (p i k).natDegree) ∧
      Degree.familyBound (wholeCurveProduct t s) (∑ i, ∏ k, (p i k).natDegree)) := by
  have h := numericElim t s ref dim chart
    (fun i => {x | ∀ f ∈ A i, MvPolynomial.aeval x f = 0})
    (fun i k => (p i k).map (algebraMap K L))
    (fun i k => Polynomial.map_ne_zero (nz i k))
    (fun i x hx k => numericIdealRoot (A i) (p i k) k (cert i k) x hx) answer
  simpa only [Polynomial.natDegree_map] using h

end Q473Plus.Effect.Payload
