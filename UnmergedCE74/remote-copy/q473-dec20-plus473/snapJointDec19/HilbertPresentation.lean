import Q473Plus.Effect.FiniteRelations

namespace Q473Plus.Effect.FiniteProof.Project19
open Payload Atlas MvPolynomial

theorem hilbertPresentation {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (alg : Algebra.FiniteType K R) :
    ∃ (m : ℕ) (x : Fin m → R) (E : List (Formula K (Fin m))),
      relations x E ∧ Algebra.adjoin K (Set.range x) = ⊤ := by
  obtain ⟨m,q,onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp alg
  let r := fun i => q (MvPolynomial.X i)
  obtain ⟨E,rel⟩ := finite_relations (K := K) r
  refine ⟨m,r,E,rel,?_⟩
  rw [Algebra.adjoin_range_eq_range_aeval,AlgHom.range_eq_top]
  have eq : aeval (R := K) r = q := by ext i; simp [r]
  exact eq.symm ▸ onto

end Q473Plus.Effect.FiniteProof.Project19
