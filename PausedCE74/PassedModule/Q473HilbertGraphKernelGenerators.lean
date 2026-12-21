import Q473HilbertGraphElimination
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K J : Type} [Field K] {d : ℕ}
    (ι : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d ⊕ J) K)
    (v : J → MvPolynomial (Fin d) K)
theorem hilbertGraphRangeKernel473
    (r : MvPolynomial (Fin d ⊕ J) K →ₐ[K] MvPolynomial (Fin d) K)
    (h : r.comp ι = AlgHom.id K _) (hv : ∀ j, r (X (Sum.inr j)) = v j) :
    Ideal.span (Set.range (fun j => X (Sum.inr j) - ι (v j))) ≤
      RingHom.ker r.toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact RingHom.mem_ker.mpr (hilbertGraphEquation473 ι r v h hv j)

theorem hilbertGraphQuotientRead473
    (I : Ideal (MvPolynomial (Fin d ⊕ J) K))
    (hgen : Ideal.span (Set.range (fun j => X (Sum.inr j) - ι (v j))) ≤ I)
    (j : J) :
    Ideal.Quotient.mk I (X (Sum.inr j)) = Ideal.Quotient.mk I (ι (v j)) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact hgen (Ideal.subset_span ⟨j, rfl⟩)

end Q473Plus.Effect.Payload
