import AtlasSectionRings19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query MvPolynomial

theorem sectionQueriesOfCrossIdeal19 {K : Type} [Field K] [Algebra K ℂ]
    {b c m r : ℕ} (z : Fin c → ℂ)
    (E : List (Formula K (Fin b ⊕ Fin c))) (N : Formula K (Fin b ⊕ Fin c))
    (F : Fin r → List (Formula K (Fin m ⊕ Fin c)))
    (l s i j : Fin r → Fin m)
    {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (x : Fin b → R) (full : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (hne : chartExpression x (specializeGraphParameter z N) ≠ 0)
    (A : Fin r → Type) [∀ a, CommRing (A a)] [∀ a, Algebra ℂ (A a)]
    (u : ∀ a, Fin m → A a)
    (gen : ∀ a, Algebra.adjoin ℂ (Set.range (u a)) = ⊤)
    (ideal : ∀ a, relations (u a) ((F a).map (specializeGraphParameter z)))
    (cert : ∀ a, MvPolynomial.X (l a) * MvPolynomial.X (i a) - MvPolynomial.X (s a) * MvPolynomial.X (j a) ∈
      Ideal.span ((fun p : Formula ℂ (Fin m) => p.poly id) ''
        {p | p ∈ (F a).map (specializeGraphParameter z)})) :
    Query.holds id (sectionPointQuery E N) z ∧
    ∀ a, Query.holds id (sectionGlueParam (F a) (l a) (s a) (i a) (j a)) z := by
  refine sectionQueriesOfRings19 z E N F l s i j x full rel hne A u gen ideal ?_
  intro a
  have mem : MvPolynomial.X (l a) * MvPolynomial.X (i a) - MvPolynomial.X (s a) * MvPolynomial.X (j a) ∈
      RingHom.ker (aeval (R := ℂ) (u a)).toRingHom := by
    rw [show RingHom.ker (aeval (R := ℂ) (u a)).toRingHom = _ from ideal a]
    exact cert a
  have hz := RingHom.mem_ker.mp mem
  change aeval (R := ℂ) (u a) (MvPolynomial.X (l a) * MvPolynomial.X (i a) - MvPolynomial.X (s a) * MvPolynomial.X (j a)) = 0 at hz
  simpa only [map_sub, map_mul, aeval_X, sub_eq_zero] using hz

#print axioms sectionQueriesOfCrossIdeal19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
