import NumericScan

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily

variable {K L I : Type} [Field K] [Field L] [Algebra K L]
  [Fintype I] {J : I → Type} [∀ i, Fintype (J i)] {m : I → ℕ}
  [DecidableEq (Polynomial K)] [∀ i, DecidableEq (MvPolynomial (J i) K)]
  (u : ℕ → Polynomial K) (v : ∀ i, ℕ → MvPolynomial (J i) K)
  (g : ∀ i, Fin (m i) → MvPolynomial (J i) K)

def numericRunRaw (arity : I → ℕ) (deg : ℕ → ℕ)
    (test : ∀ i, J i → ℕ → Bool) (h : ∀ i k, ∃ a, test i k a = true) : ℕ :=
  ∑ i, ∏ k, deg (numericRawIndex _ (h i k) (arity i))

noncomputable def numericRun (h : ∀ i k, ∃ a, numericTest u (v i) (g i) k a = true) : ℕ :=
  numericRunRaw m (fun a => (u a).natDegree) (fun i => numericTest u (v i) (g i)) h

theorem numericRunSpec [NumberField K] [DecidableEq K]
    (hu : Function.Surjective u) (hv : ∀ i, Function.Surjective (v i))
    {T B : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1) (chart : ∀ i, (J i → L) → T)
    (answer : ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∈ Z) ∧ NumericCover Z chart (fun i => Set.range (g i)))) :
    ∃ h, ExactAnswer t ref (fun Z => Z.Finite ∧ Z.ncard ≤ numericRun u v g h ∧
      Degree.familyBound (wholeCurveProduct t s) (numericRun u v g h)) := by
  obtain ⟨⟨p,nz,mem⟩,sound⟩ := numericOutput t s ref dim chart (fun i => Set.range (g i)) answer
  have h := fun i k => numericTestHit u (v i) (g i) k hu (hv i) (p i k) (nz i k) (mem i k)
  have good := fun i k => numericScanSpec u (v i) (g i) k (h i k)
  exact ⟨h,sound (fun i k => numericScan u (v i) (g i) k (h i k))
    ⟨fun i k => (good i k).1,fun i k => (good i k).2⟩⟩

end Q473Plus.Effect.Payload
