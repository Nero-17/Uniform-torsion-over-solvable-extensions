import NumericGraph
import NumericLive
import NumericProjective
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas GeometricFamily Cardinal
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem numericGraphBound {K Ω I : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (large : ℵ₀ < #Ω) [Fintype I]
    {n : ℕ} (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    {T B : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (g : T ⟶ projective I) [IsClosedImmersion (prod.lift t g)] (e : Fin n ≃ I)
    (E : Fin n → List (Formula K (Fin n))) (rel : allPatchRelations t g e E)
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1)
    {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Algebra K R]
    (u : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion u]
    (r : ChartReceipt K R (instrument ref).code (instrument ref).solver)
    (base : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (edge : Fin (liveIndices E).card → Query K (Fin r.arity ⊕ Fin n))
    (graph : ∀ i, NumericGraph r t g e u Ω (liveNumbering t g e E rel i) (edge i)) :
    let target := fun i => Atlas.Query.both
      (GeometricFamily.Ranked.ChildTags.patchBase (E (((liveIndices E).orderIsoOfFin rfl i).val)))
      (numericEdgeQuery r (edge i))
    ∃ hit : ∀ i, ∃ k, numericSystemTest (numericField r.α) solve (target i) k = true,
      let v := fun i => numericSystemFind (numericField r.α) solve (target i) (hit i)
      ∃ h, Degree.familyBound (wholeCurveProduct t s)
        (numericBound (n := fun _ => n) (m := fun i => (v i).1) (numericField r.α) (fun i => (v i).2) h) := by
  let d := liveNumbering t g e E rel
  let target := fun i => Atlas.Query.both
    (GeometricFamily.Ranked.ChildTags.patchBase (E (((liveIndices E).orderIsoOfFin rfl i).val)))
    (numericEdgeQuery r (edge i))
  refine numericLiveBound large solve correct t g e E rel s ref dim u r base target ?_
  intro i y
  have h := numericTransition_spec r t g e u E rel (d i) (edge i)
    (numericGraph_transition r t g e u E rel base (d i) (edge i) (graph i)) y
  unfold d at h
  rw [liveNumbering_value] at h
  exact h
#print axioms numericGraphBound
end Q473Plus.Effect.Payload
