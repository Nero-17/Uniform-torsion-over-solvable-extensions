import HilbertSingleIdeal

namespace Q473Plus.Effect.Payload.HilbertSingle

variable {K L G : Type} [Field K] [Field L] [Algebra K L] {n d : ℕ}

theorem rowPoly_aeval473 (a : Exp n d → K) (x : Fin n → L) :
    MvPolynomial.aeval x (rowPoly a) =
      ∑ e, algebraMap K L (a e) * monomial x e := by
  simp only [rowPoly, monomial, map_sum, map_mul, MvPolynomial.aeval_C,
    map_prod, map_pow, MvPolynomial.aeval_X]

theorem rowIdeal_le_evalKer473 (a : G → Exp n d → K) (x : Fin n → L) :
    rowIdeal a ≤ RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom ↔
      ∀ i, (∑ e, algebraMap K L (a i e) * monomial x e) = 0 := by
  unfold rowIdeal
  rw [Ideal.span_le]
  constructor
  · intro h i
    have hi : MvPolynomial.aeval x (rowPoly (a i)) = 0 :=
      h (Set.mem_range_self i)
    exact (rowPoly_aeval473 (a i) x).symm.trans hi
  · intro h b hb
    obtain ⟨i, rfl⟩ := hb
    change MvPolynomial.aeval x (rowPoly (a i)) = 0
    exact (rowPoly_aeval473 (a i) x).trans (h i)

theorem chartRows_eval_all473 [Fintype G] [DecidableEq L] (p : G ↪ Exp n d)
    (z : Free p → K) (x : Fin n → L) :
    Ideal.map (MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) z))
        (rowIdeal (universalRows p)) ≤
      RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom ↔
      (Finset.univ : Finset G).filter (fun i =>
        (∑ e, algebraMap K L (chartRow p (pad p z) i e) * monomial x e) ≠ 0) = ∅ := by
  rw [universal_ideal p z, rowIdeal_le_evalKer473]
  simp [Finset.filter_eq_empty_iff]

end Q473Plus.Effect.Payload.HilbertSingle
