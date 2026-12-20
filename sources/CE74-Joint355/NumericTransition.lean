import NumericEdge
import NumericProjImage
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas GeometricFamily.Ranked.ChildTags
variable {K R Ω I : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  [CommRing R] [Algebra K R] [DecidableEq R] [Field Ω] [Algebra K Ω] {n : ℕ} [Fintype I]
  {machine : Nat.Partrec.Code} {solver : Input × ℤ →. Cut} (r : ChartReceipt K R machine solver)
  {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K))
  (g : T ⟶ projective I) [IsClosedImmersion (prod.lift t g)] (e : Fin n ≃ I)
  (u : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion u]

def NumericTransition (Ω : Type) [Field Ω] [Algebra K Ω] (i : live g)
    (edge : Query K (Fin r.arity ⊕ Fin n)) : Prop :=
  ∀ (y : Fin n → Ω) (x : PrimeSpectrum Γ(T,projectiveOpen g i)),
    numericProjMap t g e i x = numericKernel (K := K) y →
    let w := (projective_affine g t i).fromSpec x
    (∀ z : Fin r.arity → Ω, Atlas.Query.holds id edge (Sum.elim z y) →
      Atlas.Query.holds id (patchBase r.eqs) z →
      ∃ v : R →ₐ[K] Ω, (∀ k, v (r.x k) = z k) ∧
        (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ u) (IsLocalRing.closedPoint Ω) = w) ∧
    (w ∈ Set.range u → ∃ z : Fin r.arity → Ω,
      Atlas.Query.holds id edge (Sum.elim z y) ∧ Atlas.Query.holds id (patchBase r.eqs) z)

set_option backward.isDefEq.respectTransparency false in
theorem numericTransition_spec (E : Fin n → List (Formula K (Fin n))) (rel : allPatchRelations t g e E)
    (i : live g) (edge : Query K (Fin r.arity ⊕ Fin n))
    (ok : NumericTransition r t g e u Ω i edge) (y : Fin n → Ω) :
    Atlas.Query.holds id (.both (patchBase (E (e.symm i.val))) (numericEdgeQuery r edge)) y ↔
      numericKernel (K := K) y ∈ numericProjMap t g e i '' ((projective_affine g t i).fromSpec ⁻¹'
        (patchOpen u (evaluateRing r.α (List.ofFn r.x) r.out.2 * r.sectionValue))ᶜ) := by
  rw [Atlas.Query.holds,numericProjImage t g e E rel i y]
  constructor
  · rintro ⟨⟨x,hx⟩,he⟩
    exact ⟨x,(numericEdgeQuery_spec r edge u y _ (ok y x hx).1 (ok y x hx).2).mp he,hx⟩
  · rintro ⟨x,hx,eq⟩
    exact ⟨⟨x,eq⟩,(numericEdgeQuery_spec r edge u y _ (ok y x eq).1 (ok y x eq).2).mpr hx⟩
end Q473Plus.Effect.Payload
