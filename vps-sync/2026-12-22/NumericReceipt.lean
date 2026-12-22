import NumericPatch
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily Atlas PrimeSpectrum
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I]
  {n m : I → ℕ} (c : ℕ → K) (g : ∀ i, Fin (m i) → Formula K (Fin (n i)))
  {T B : Scheme.{0}} [IsIntegral T] {U : I → Scheme.{0}}
  (j : ∀ i, U i ⟶ T) [∀ i, IsOpenImmersion (j i)]
  (a : ∀ i, U i → PrimeSpectrum (MvPolynomial (Fin (n i)) K))

theorem numericReceiptBound (hc : Function.Surjective c)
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
    ∃ h, Degree.familyBound (wholeCurveProduct t s) (numericBound c g h) := by
  obtain ⟨cl,miss,points⟩ := exact_curve_cut t u base _ _ r.cut_ne r.section_ne r.zero
  have atlas := numericPatch g j a
    (exactCurveCut u (evaluateRing r.α (List.ofFn r.x) r.out.2) r.sectionValue)
    inj cover charts
  obtain ⟨h,_,_,_,_,_,_,_,_,_,_,bound⟩ := numericAtlasBound c g hc t s ref dim
    ⟨R,‹CommRing R›,‹IsDomain R›,‹Algebra K R›,u,‹IsOpenImmersion u›,r,base,cl,miss,points,atlas⟩
  exact ⟨h,bound⟩
end Q473Plus.Effect.Payload
