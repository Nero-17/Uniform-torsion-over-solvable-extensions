import Q473Plus.Effect.CandidateDominance
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry MvPolynomial Atlas
variable {T : Scheme.{0}} [IsIntegral T] {A R L : Type} [CommRing A] [IsDomain A] [CommRing R]
  [Field L] [Algebra L A] [Algebra L R] [Encodable L] [DecidableEq L] {d : ℕ}
theorem dominanceCheck_image (k : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion k]
    (σ : A →ₐ[L] R) (x : Fin d → A) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (E G : List (Formula L (Fin d))) (rel : relations x E)
    (im : relations (σ ∘ x) G) :
    let j := IsScalarTower.toAlgHom L A (FractionRing A)
    dominanceCheck (j ∘ x) E ((map_relations j (IsFractionRing.injective A (FractionRing A)) x E).mpr rel) G = true ↔
    IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) := by
  intro j
  apply dominanceCheck_spec k σ.toRingHom j (IsFractionRing.injective A (FractionRing A)) x full E rel G
  have h : σ.comp (aeval x) = aeval (σ ∘ x) := by ext i; simp
  change RingHom.ker (σ.comp (aeval x)).toRingHom = _
  rw [h]
  exact im
#print axioms dominanceCheck_image
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
