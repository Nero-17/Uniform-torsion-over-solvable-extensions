import NumericReceipt
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily Atlas PrimeSpectrum
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I]
  {n m : I → ℕ} (g : ∀ i, Fin (m i) → Formula K (Fin (n i)))
  {T B : Scheme.{0}} [IsIntegral T] {U : I → Scheme.{0}}
  (j : ∀ i, U i ⟶ T) [∀ i, IsOpenImmersion (j i)]
  (a : ∀ i, U i → PrimeSpectrum (MvPolynomial (Fin (n i)) K))

def numericField (α : K) (k : ℕ) : K :=
  value α ((Encodable.decode (α := Coeff) k).getD [])

theorem numericField_onto (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) :
    Function.Surjective (numericField α) := by
  intro x
  refine ⟨Encodable.encode (encode α gen x).val,?_⟩
  simp only [numericField,Encodable.encodek,Option.getD_some]
  exact (encode α gen x).property

theorem numericFieldBound
    (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    (inj : ∀ i, Function.Injective (a i)) (cover : ∀ z : T, ∃ i x, j i x = z)
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (u : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion u]
    (r : ChartReceipt K R (instrument ref).code (instrument ref).solver)
    (base : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (charts : ∀ i, numericZeros g i = a i '' (j i ⁻¹'
      (patchOpen u (evaluateRing r.α (List.ofFn r.x) r.out.2 * r.sectionValue))ᶜ)) :
    ∃ h, Degree.familyBound (wholeCurveProduct t s) (numericBound (numericField r.α) g h) := by
  exact numericReceiptBound (numericField r.α) g j a (numericField_onto r.α r.hf.2)
    t s ref dim inj cover u r base charts
end Q473Plus.Effect.Payload
