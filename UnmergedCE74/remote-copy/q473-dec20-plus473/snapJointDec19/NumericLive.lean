import NumericQuery
import NumericProjective
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas GeometricFamily Cardinal
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem numericLiveBound {K Ω I : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (large : ℵ₀ < #Ω) [Fintype I]
    {n : ℕ} (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    {T B : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (g : T ⟶ projective I) [IsClosedImmersion (prod.lift t g)] (e : Fin n ≃ I)
    (E : Fin n → List (Formula K (Fin n))) (rel : allPatchRelations t g e E)
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (u : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion u]
    (r : ChartReceipt K R (instrument ref).code (instrument ref).solver)
    (base : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (target : Fin (liveIndices E).card → Query K (Fin n))
    (spec : ∀ i (y : Fin n → Ω), let k := liveNumbering t g e E rel i
      Atlas.Query.holds id (target i) y ↔
      numericKernel (K := K) y ∈ numericProjMap t g e k '' ((projective_affine g t k).fromSpec ⁻¹'
        (patchOpen u (evaluateRing r.α (List.ofFn r.x) r.out.2 * r.sectionValue))ᶜ)) :
    ∃ hit : ∀ i, ∃ k, numericSystemTest (numericField r.α) solve (target i) k = true,
      let v := fun i => numericSystemFind (numericField r.α) solve (target i) (hit i)
      ∃ h, Degree.familyBound (wholeCurveProduct t s)
        (numericBound (n := fun _ => n) (m := fun i => (v i).1) (numericField r.α) (fun i => (v i).2) h) := by
  let d := liveNumbering t g e E rel
  exact numericQueryBound large (n := fun _ => n) solve correct target
    (U := fun i => Spec Γ(T,projectiveOpen g (d i)))
    (fun i => (projective_affine g t (d i)).fromSpec)
    (fun i => numericProjMap t g e (d i)) (fun i => numericProjEmb t g e (d i))
    (numericProjCover t g d) t s ref dim u r base spec
end Q473Plus.Effect.Payload
