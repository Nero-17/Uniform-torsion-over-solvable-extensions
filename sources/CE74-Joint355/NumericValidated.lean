import NumericActual
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GeometricFamily Atlas

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem numericValidatedCurve {K : Type} [Field K] [NumberField K] [DecidableEq K] {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) {I : Type} [Fintype I] (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)] (empty : emptyLogReference t) (ref : primeSolverReference) (citations : SchemeCitations) (dim : topologicalKrullDim T = 1) (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = 1) (ext : NormalizedExtension) {B : Scheme.{0}} (s : B ⟶ Spec (CommRingCat.of K)) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra K R)
      (u : Spec (CommRingCat.of R) ⟶ T) (_ : IsOpenImmersion u)
      (r : ChartReceipt K R (instrument ref).code (instrument ref).solver),
      u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R)) ∧
      ∃ (J : Type) (_ : Fintype J) (n m : J → ℕ) (eqs : ∀ i, Fin (m i) → Formula K (Fin (n i))),
        NumericAtlas eqs (exactCurveCut u (evaluateRing r.α (List.ofFn r.x) r.out.2) r.sectionValue) ∧
        ∃ h, Degree.familyBound (wholeCurveProduct t s) (numericBound (numericField r.α) eqs h) := by
  obtain ⟨R,ring,dom,alg,u,imm,r,base,_⟩ := validatedCurve t g empty ref citations dim general ext
  exact ⟨R,ring,dom,alg,u,imm,r,base,numericActualBound t s ref dim u r base⟩

#print axioms numericValidatedCurve
end Q473Plus.Effect.Payload
