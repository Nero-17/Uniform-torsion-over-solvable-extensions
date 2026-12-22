import Q473Plus.Effect.AffineEdge

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas MvPolynomial

theorem atlasGraphExpression {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {n m : ℕ}
    (coord : Fin n → A) (full : Algebra.adjoin K (Set.range coord) = ⊤)
    (r : Fin m → B) (span : Algebra.adjoin K (Set.range r) = ⊤)
    (σ : A →ₐ[K] B) (w : A) :
    ∃ (W : Formula K (Fin n)) (G : Fin n → Formula K (Fin m)),
      chartExpression coord W = w ∧ ∀ i, σ (coord i) = chartExpression r (G i) := by
  have onto : Function.Surjective (aeval (R := K) coord) := by
    rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
  obtain ⟨p, hp⟩ := onto w
  obtain ⟨W, rfl⟩ := formula_surj p
  have rep (i : Fin n) : ∃ g : Formula K (Fin m), σ (coord i) = chartExpression r g := by
    have surj : Function.Surjective (aeval (R := K) r) := by
      rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨q, hq⟩ := surj (σ (coord i))
    obtain ⟨g, rfl⟩ := formula_surj q
    exact ⟨g, hq.symm.trans (expression_aeval r g)⟩
  choose G hG using rep
  exact ⟨W, G, (expression_aeval coord W).symm.trans hp, hG⟩

#print axioms atlasGraphExpression
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
