import SearchLift21Raw

namespace Q473Plus.Effect.FiniteProof.Lift19

theorem factor21 {T V K S Ω : Type} [Field K] [CommRing S] [Field Ω] [Algebra K Ω]
    (i : T ≃ V) (E H : List (MvPolynomial T K)) (q : MvPolynomial V K →+* S)
    (hq : Function.Surjective q)
    (ker : RingHom.ker q ≤ Ideal.span (Set.range fun p : {p // p ∈ E} =>
      MvPolynomial.rename i p.val))
    (v : V → Ω) (hv : Raw21 E H (v ∘ i)) :
    ∃ w : S →+* Ω, w.comp q = (MvPolynomial.aeval (R := K) v).toRingHom := by
  let g := (MvPolynomial.aeval (R := K) v).toRingHom
  have h : RingHom.ker q ≤ RingHom.ker g := by
    apply ker.trans
    apply Ideal.span_le.mpr
    rintro _ ⟨p, rfl⟩
    apply RingHom.mem_ker.mpr
    change MvPolynomial.aeval v (MvPolynomial.rename i p.val) = 0
    rw [MvPolynomial.aeval_rename]
    exact hv.1 p.val p.property
  refine ⟨q.liftOfSurjective hq ⟨g,h⟩, ?_⟩
  apply RingHom.ext
  intro p
  exact q.liftOfSurjective_comp_apply hq ⟨g,h⟩ p

#print axioms factor21
end Q473Plus.Effect.FiniteProof.Lift19
