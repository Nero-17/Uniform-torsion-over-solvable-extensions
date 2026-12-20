import TowerRingChart
namespace Q473Plus.Cad
theorem tower_ring_chart_eval
    {k K P : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup P] [Module k P]
    (T : LocalCoefficients k K P)
    (I : Ideal (MvPolynomial (Fin T.r) k))
    (S : Set (MvPolynomial (Fin T.r) k)) (hI : I = Ideal.span S)
    (i : Fin T.r) (j : Fin T.s)
    (hi : T.x i ≠ 0) (hj : T.v i j ≠ 0)
    (hS : ∀ p ∈ S, T.ratioEval i j p = 0) :
    ∃ e : (MvPolynomial (Fin T.r) k ⧸ I) →ₐ[k]
        Algebra.adjoin k
          (insert (T.v i j)⁻¹ (Set.range fun l => T.x l / T.x i)),
      (∀ p, e (Ideal.Quotient.mk I p) = T.ratioEval i j p) ∧
      e (Ideal.Quotient.mk I (MvPolynomial.X T.o)) = T.h i j := by
  have hk : I ≤ RingHom.ker (T.ratioEval i j).toRingHom := by
    rw [hI]
    apply Ideal.span_le.mpr
    intro p hp
    exact hS p hp
  let e := Ideal.Quotient.liftₐ I (T.ratioEval i j) (fun p hp => hk hp)
  refine ⟨e, fun _ => rfl, ?_⟩
  change T.ratioEval i j (MvPolynomial.X T.o) = T.h i j
  unfold LocalCoefficients.ratioEval
  rw [MvPolynomial.aeval_X]
  exact Subtype.ext (T.heq i j hi hj).symm
end Q473Plus.Cad
