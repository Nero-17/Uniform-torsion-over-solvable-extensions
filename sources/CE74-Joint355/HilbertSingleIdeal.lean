import HilbertSingleCriterion
namespace Q473Plus.Effect.Payload.HilbertSingle
variable {R L G : Type} [CommRing R] [CommRing L] {n d : ℕ}

noncomputable def rowPoly (a : Exp n d → R) : MvPolynomial (Fin n) R :=
  ∑ e, MvPolynomial.C (a e) * ∏ i, MvPolynomial.X i ^ e.val i

theorem rowPoly_eval {K : Type} [Field K] (a : Exp n d → K) (x : Fin n → K) :
    MvPolynomial.eval x (rowPoly a) = ∑ e, a e * monomial x e := by
  simp only [rowPoly, monomial, map_sum, map_mul, MvPolynomial.eval_C,
    map_prod, map_pow, MvPolynomial.eval_X]

theorem rowPoly_map (f : R →+* L) (a : Exp n d → R) :
    MvPolynomial.map f (rowPoly a) = rowPoly (fun e => f (a e)) := by
  simp [rowPoly, map_sum, map_prod]

noncomputable def rowIdeal (a : G → Exp n d → R) : Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (Set.range (fun i => rowPoly (a i)))

theorem rowIdeal_map (f : R →+* L) (a : G → Exp n d → R) :
    Ideal.map (MvPolynomial.map f) (rowIdeal a) = rowIdeal (fun i e => f (a i e)) := by
  unfold rowIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  simp only [Function.comp_def, rowPoly_map]

theorem universal_ideal {K : Type} [Field K] [Fintype G] (p : G ↪ Exp n d)
    (z : Free p → K) :
    Ideal.map (MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) z))
      (rowIdeal (universalRows p)) = rowIdeal (chartRow p (pad p z)) := by
  rw [rowIdeal_map]
  simp only [universal_eval]

#print axioms universal_ideal
end Q473Plus.Effect.Payload.HilbertSingle

