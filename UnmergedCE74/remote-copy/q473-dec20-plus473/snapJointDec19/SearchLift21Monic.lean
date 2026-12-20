import SearchLift21Roots
import SearchLift21Tables

namespace Q473Plus.Effect.FiniteProof.Lift19
variable {s : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

noncomputable def monic21 (P : Polynomial (MvPolynomial (Fin s) K)) : Polys21 K 1 s :=
  ([P.eval₂ (MvPolynomial.rename Sum.inr).toRingHom (MvPolynomial.X (.inl 0))], [])

theorem monic21_spec (P : Polynomial (MvPolynomial (Fin s) K))
    (u : Fin s → Ω) (y : Fin 1 → Ω) :
    Raw21 (monic21 P).1 (monic21 P).2 (Sum.elim y u) ↔
      (P.map (MvPolynomial.aeval u).toRingHom).eval (y 0) = 0 := by
  have h : (Sum.elim y u) ∘ Sum.inr = u := rfl
  have ev : MvPolynomial.aeval (Sum.elim y u)
      (P.eval₂ (MvPolynomial.rename Sum.inr).toRingHom (MvPolynomial.X (.inl 0))) =
      (P.map (MvPolynomial.aeval u).toRingHom).eval (y 0) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.map_add,
        Polynomial.eval_add]
    | monomial n a =>
      simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial, MvPolynomial.aeval_rename, h]
  rw [← ev]
  simp [Raw21, monic21]

theorem monic21_card (P : Polynomial (MvPolynomial (Fin s) K)) (hP : P.Monic)
    (u : Fin s → Ω) :
    Finite {y : Fin 1 → Ω // Raw21 (monic21 P).1 (monic21 P).2 (Sum.elim y u)} ∧
    Nat.card {y : Fin 1 → Ω // Raw21 (monic21 P).1 (monic21 P).2 (Sum.elim y u)} ≤
      P.natDegree := by
  exact roots21 P.natDegree _ (P.map (MvPolynomial.aeval u).toRingHom)
    (hP.map _).ne_zero Polynomial.natDegree_map_le (fun y => (monic21_spec P u y).mp)

#print axioms monic21_spec
#print axioms monic21_card
end Q473Plus.Effect.FiniteProof.Lift19
