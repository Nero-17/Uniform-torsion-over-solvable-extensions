import NumericField
import NumericPatchEquations
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily Atlas PrimeSpectrum
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I]
  {n m l : I → ℕ} (g : ∀ i, Fin (m i) → Formula K (Fin (n i)))
  (f : ∀ i, Fin (l i) → Formula K (Fin (n i)))
  {T B : Scheme.{0}} [IsIntegral T] {U : I → Scheme.{0}}
  (j : ∀ i, U i ⟶ T) [∀ i, IsOpenImmersion (j i)]
  (a : ∀ i, U i → PrimeSpectrum (MvPolynomial (Fin (n i)) K))

theorem numericBasisBound
    (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    (inj : ∀ i, Function.Injective (a i)) (cover : ∀ z : T, ∃ i x, j i x = z)
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (u : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion u]
    (r : ChartReceipt K R (instrument ref).code (instrument ref).solver)
    (base : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (chart : ∀ i, numericZeros g i = Set.range (a i))
    (basis : ∀ i x, j i x ∈ patchOpen u
       (evaluateRing r.α (List.ofFn r.x) r.out.2 * r.sectionValue) ↔
       ∃ k, (f i k).poly id ∉ (a i x).asIdeal) :
    ∃ h, Degree.familyBound (wholeCurveProduct t s)
      (numericBound (m := fun i => m i + l i) (numericField r.α)
        (fun i => Fin.append (g i) (f i)) h) := by
  exact numericFieldBound (m := fun i => m i + l i) (fun i => Fin.append (g i) (f i))
    j a t s ref dim inj cover u r base (numericPatchEquations g f j a _ chart basis)
end Q473Plus.Effect.Payload
