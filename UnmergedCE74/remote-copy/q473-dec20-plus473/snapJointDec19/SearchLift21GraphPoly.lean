import SearchLift21Raw
import SearchLift21Tables
namespace Q473Plus.Effect.FiniteProof.Lift19
open MvPolynomial
variable {T K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ}

noncomputable def graphPoly21 (i : T → Fin p) (E H : List (MvPolynomial T K))
    (A B : MvPolynomial (Fin p) K) : Polys21 K 1 p :=
  ((X (Sum.inl 0) * rename Sum.inr B - rename Sum.inr A) ::
    E.map (rename (Sum.inr ∘ i)), H.map (rename (Sum.inr ∘ i)))

theorem graphPoly21_spec (i : T → Fin p) (E H : List (MvPolynomial T K))
    (A B : MvPolynomial (Fin p) K) (v : Fin p → Ω) (y : Fin 1 → Ω) :
    Raw21 (graphPoly21 i E H A B).1 (graphPoly21 i E H A B).2 (Sum.elim y v) ↔
      Raw21 E H (v ∘ i) ∧ y 0 * MvPolynomial.aeval v B = MvPolynomial.aeval v A := by
  have src : (aeval (Sum.elim y v)).comp
      (rename (Sum.inr ∘ i) : MvPolynomial T K →ₐ[K] _) = aeval (v ∘ i) := by
    ext t
    simp
  have dst : (aeval (Sum.elim y v)).comp
      (rename Sum.inr : MvPolynomial (Fin p) K →ₐ[K] _) = aeval v := by
    ext t
    simp
  have hs (q : MvPolynomial T K) :
      aeval (Sum.elim y v) (rename (Sum.inr ∘ i) q) = aeval (v ∘ i) q :=
    DFunLike.congr_fun src q
  have hd (q : MvPolynomial (Fin p) K) :
      aeval (Sum.elim y v) (rename Sum.inr q) = aeval v q :=
    DFunLike.congr_fun dst q
  simp [Raw21, graphPoly21, hs, hd, sub_eq_zero, and_assoc, and_left_comm, and_comm]

#print axioms graphPoly21_spec
end Q473Plus.Effect.FiniteProof.Lift19
