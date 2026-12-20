import NumericKernel
import NumericSystem
import NumericField
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas GeometricFamily Cardinal

set_option backward.isDefEq.respectTransparency false in
theorem numericQueryBound {K Ω I : Type} [Field K] [NumberField K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (large : ℵ₀ < #Ω) [Fintype I]
    {n : I → ℕ} (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (target : ∀ i, Query K (Fin (n i)))
    {T B : Scheme.{0}} [IsIntegral T] {U : I → Scheme.{0}}
    (j : ∀ i, U i ⟶ T) [∀ i, IsOpenImmersion (j i)]
    (a : ∀ i, U i → PrimeSpectrum (MvPolynomial (Fin (n i)) K))
    (emb : ∀ i, Topology.IsClosedEmbedding (a i))
    (cover : ∀ z : T, ∃ i x, j i x = z)
    (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (u : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion u]
    (r : ChartReceipt K R (instrument ref).code (instrument ref).solver)
    (base : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (spec : ∀ i (y : Fin (n i) → Ω), Atlas.Query.holds id (target i) y ↔
      numericKernel (K := K) y ∈ a i '' (j i ⁻¹'
        (patchOpen u (evaluateRing r.α (List.ofFn r.x) r.out.2 * r.sectionValue))ᶜ)) :
    ∃ hit : ∀ i, ∃ k, numericSystemTest (numericField r.α) solve (target i) k = true,
      let v := fun i => numericSystemFind (numericField r.α) solve (target i) (hit i)
      ∃ h, Degree.familyBound (wholeCurveProduct t s)
        (numericBound (m := fun i => (v i).1) (numericField r.α) (fun i => (v i).2) h) := by
  have : Countable K := Function.Injective.countable (NumberField.integralBasis K).repr.injective
  have cl := (patch_open u (evaluateRing r.α (List.ofFn r.x) r.out.2 * r.sectionValue)).isClosed_compl
  choose hit eq using fun i => numericSystemComplete (numericField r.α) solve (target i)
    (numericField_onto r.α r.hf.2) correct (numericKernel_onto large) _
    ((emb i).isClosedMap _ (cl.preimage (j i).continuous)) (spec i)
  let v := fun i => numericSystemFind (numericField r.α) solve (target i) (hit i)
  exact ⟨hit,numericFieldBound (m := fun i => (v i).1) (fun i => (v i).2) j a t s ref dim
    (fun i => (emb i).injective) cover u r base eq⟩
end Q473Plus.Effect.Payload
