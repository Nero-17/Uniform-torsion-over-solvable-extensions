import NumericRowBound
import NumericCrossGraph
import NumericLive
import NumericProjective
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas GeometricFamily Cardinal
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem numericPivotBound {K Ω I : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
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
    (k : live g) (hk : ⊤ ≤ u ⁻¹ᵁ projectiveOpen g k)
    :
    let row := fun b => (localFormula r.x r.full (chartScalar u hk (allRatio g (e b) k))).val
    let edge := fun i : Fin (liveIndices E).card =>
      numericCross row ((liveIndices E).orderIsoOfFin rfl i).val (List.finRange n)
    let target := fun i => Atlas.Query.both
      (GeometricFamily.Ranked.ChildTags.patchBase (E (((liveIndices E).orderIsoOfFin rfl i).val)))
      (numericEdgeQuery r (edge i))
    ∃ hit : ∀ i, ∃ k, numericSystemTest (numericField r.α) solve (target i) k = true,
      let v := fun i => numericSystemFind (numericField r.α) solve (target i) (hit i)
      ∃ h, Degree.familyBound (wholeCurveProduct t s)
        (numericBound (n := fun _ => n) (m := fun i => (v i).1) (numericField r.α) (fun i => (v i).2) h) := by
  exact numericRowBound large solve correct t g e E rel s ref dim u r base k hk
    (fun b => (localFormula r.x r.full (chartScalar u hk (allRatio g (e b) k))).val)
    (fun b => (localFormula r.x r.full (chartScalar u hk (allRatio g (e b) k))).property)
#print axioms numericPivotBound
end Q473Plus.Effect.Payload
