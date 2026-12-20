import NumericSpectrum
import NumericBound
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily Atlas PrimeSpectrum
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I]
  {n m : I → ℕ} (c : ℕ → K) (g : ∀ i, Fin (m i) → Formula K (Fin (n i)))

def NumericAtlas {T : Type} (Z : Set T) : Prop :=
  ∃ j : ∀ i, ↥(zeroLocus (Ideal.span (Set.range fun l => (g i l).poly id) :
      Set (MvPolynomial (Fin (n i)) K))) ↪ Z, ∀ z : Z, ∃ i p, j i p = z

theorem numericAtlasBound (hc : Function.Surjective c)
    {T B : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    (answer : ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∈ Z) ∧ NumericAtlas g Z)) :
    ∃ h, ExactAnswer t ref (fun Z => Z.Finite ∧ Z.ncard ≤ numericBound c g h ∧
      Degree.familyBound (wholeCurveProduct t s) (numericBound c g h)) := by
  obtain ⟨R,ring,dom,alg,j,imm,r,base,cl,miss,cover,charts,onto⟩ := answer
  obtain ⟨chart,valid⟩ := numericSpectrumCover (AlgebraicClosure K) _
    (curve_closed_finite t dim _ cl ⟨_,miss⟩)
    (fun i => Set.range fun l => (g i l).poly id) charts onto
  exact numericBoundSpec c g hc t s ref dim chart
    ⟨R,ring,dom,alg,j,imm,r,base,cl,miss,cover,valid⟩

end Q473Plus.Effect.Payload
