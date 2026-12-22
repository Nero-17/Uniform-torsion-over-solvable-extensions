import SearchLift21Read
import SearchLift21Raw
import SearchLift21Tables

namespace Q473Plus.Effect.FiniteProof.Lift19
variable {s p : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

noncomputable def dst21 (j : (Fin (s+1) ⊕ Fin p) ≃ (Fin 1 ⊕ Fin (s+p)))
    (g : Polys21 K 1 (s+p)) : Polys21 K (s+1) p :=
  (g.1.map (MvPolynomial.rename j.symm), g.2.map (MvPolynomial.rename j.symm))

theorem dst21_spec (j : (Fin (s+1) ⊕ Fin p) ≃ (Fin 1 ⊕ Fin (s+p)))
    (g : Polys21 K 1 (s+p)) (v : Fin 1 ⊕ Fin (s+p) → Ω) :
    Raw21 (dst21 j g).1 (dst21 j g).2 (v ∘ j) ↔ Raw21 g.1 g.2 v := by
  have h : (v ∘ j) ∘ j.symm = v := by
    funext i
    simp
  simp [dst21, Raw21, MvPolynomial.aeval_rename, h]

#print axioms dst21_spec
end Q473Plus.Effect.FiniteProof.Lift19
