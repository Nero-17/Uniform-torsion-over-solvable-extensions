import SearchExtend19Codes

namespace Q473Plus.Effect.FiniteProof.Extend19
variable {K L ι : Type} [Field K] [Field L]

theorem tables (f : K →+* L) (src : ℕ → MvPolynomial ι K)
    (dst : ℕ → MvPolynomial ι L) (extend : ℕ → ℕ)
    (compat : ∀ i, dst (extend i) = MvPolynomial.map f (src i))
    (e n e' n' : List ℕ) (ok : compareCodes extend e n e' n' = true) :
    e'.map dst = (e.map src).map (MvPolynomial.map f) ∧
    n'.map dst = (n.map src).map (MvPolynomial.map f) := by
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
  exact ⟨decodeMap src dst _ extend compat e, decodeMap src dst _ extend compat n⟩

#print axioms tables
end Q473Plus.Effect.FiniteProof.Extend19
