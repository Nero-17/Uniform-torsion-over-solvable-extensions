import Q473HilbertRowsZeroLocus
namespace Q473Plus.Effect.Payload.HilbertSingle

variable {K L G : Type} [Field K] [Field L] [Algebra K L] {n d : ℕ} [Fintype G]

theorem chartRows_homogeneous473 (a : Exp n d → K) (x : Fin n → L) (c : L) :
    MvPolynomial.aeval (fun j => c * x j) (rowPoly a) =
      c ^ d * MvPolynomial.aeval x (rowPoly a) := by
  rw [rowPoly_aeval473, rowPoly_aeval473, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have factors (s : Finset (Fin n)) : (∏ j ∈ s, c ^ e.val j) =
      c ^ (∑ j ∈ s, e.val j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, pow_add]
  simp only [monomial, mul_pow, Finset.prod_mul_distrib, factors, e.property]
  exact mul_left_comm _ _ _

theorem chartRows_cone473 (p : G ↪ Exp n d) (z : Free p → K)
    (x : Fin n → L) (c : L)
    (hx : Ideal.map (MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) z))
        (rowIdeal (universalRows p)) ≤
      RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom) :
    Ideal.map (MvPolynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom K) z))
        (rowIdeal (universalRows p)) ≤
      RingHom.ker (MvPolynomial.aeval (R := K) (fun j => c * x j)).toRingHom := by
  rw [universal_ideal p z, rowIdeal, Ideal.span_le] at hx ⊢
  rintro _ ⟨i, rfl⟩
  have hi : MvPolynomial.aeval x (rowPoly (chartRow p (pad p z) i)) = 0 :=
    hx (Set.mem_range_self i)
  change MvPolynomial.aeval (fun j => c * x j) (rowPoly (chartRow p (pad p z) i)) = 0
  rw [chartRows_homogeneous473, hi, mul_zero]

end Q473Plus.Effect.Payload.HilbertSingle
