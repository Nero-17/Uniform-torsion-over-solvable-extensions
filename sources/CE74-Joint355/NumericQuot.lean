import NumericBasis
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily Atlas PrimeSpectrum
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I]
  {n m l : I → ℕ} (g : ∀ i, Fin (m i) → Formula K (Fin (n i)))
  (f : ∀ i, Fin (l i) → Formula K (Fin (n i)))
  {T B : Scheme.{0}} [IsIntegral T]

noncomputable abbrev numericQuot (i : I) :=
  MvPolynomial (Fin (n i)) K ⧸ Atlas.Query.equations id (g i)

theorem numericQuotBound
    (j : ∀ i, Spec (CommRingCat.of (numericQuot g i)) ⟶ T) [∀ i, IsOpenImmersion (j i)]
    (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    (cover : ∀ z : T, ∃ i x, j i x = z)
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (u : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion u]
    (r : ChartReceipt K R (instrument ref).code (instrument ref).solver)
    (base : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (basis : ∀ i (x : PrimeSpectrum (numericQuot g i)), j i x ∈ patchOpen u
       (evaluateRing r.α (List.ofFn r.x) r.out.2 * r.sectionValue) ↔
       ∃ k, Ideal.Quotient.mk (Atlas.Query.equations id (g i)) ((f i k).poly id) ∉ x.asIdeal) :
    ∃ h, Degree.familyBound (wholeCurveProduct t s)
      (numericBound (m := fun i => m i + l i) (numericField r.α)
        (fun i => Fin.append (g i) (f i)) h) := by
  let q := fun i => Ideal.Quotient.mk (Atlas.Query.equations id (g i))
  refine numericBasisBound g f j (fun i => PrimeSpectrum.comap (q i)) t s ref dim
    (fun i => comap_injective_of_surjective (q i) Ideal.Quotient.mk_surjective)
    cover u r base ?_ basis
  intro i
  have hr := range_comap_of_surjective _ (q i) Ideal.Quotient.mk_surjective
  unfold q at hr
  rw [Ideal.mk_ker] at hr
  exact hr.symm
end Q473Plus.Effect.Payload
