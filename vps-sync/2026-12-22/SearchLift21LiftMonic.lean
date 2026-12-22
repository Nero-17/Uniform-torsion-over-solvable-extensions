import SearchLift21Raw
import Mathlib.Algebra.Polynomial.Lifts

namespace Q473Plus.Effect.FiniteProof.Lift19

theorem liftMonic21 {A R : Type} [CommRing A] [CommRing R] [Nontrivial R]
    (q : A →+* R) (hq : Function.Surjective q) (P : Polynomial R) (h : P.Monic) :
    ∃ Q : Polynomial A, Q.Monic ∧ Q.map q = P := by
  have hp : P ∈ Polynomial.lifts q := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => hq (P.coeff n)
  obtain ⟨Q, he, _, hm⟩ := Polynomial.lifts_and_degree_eq_and_monic hp h
  exact ⟨Q, hm, he⟩

#print axioms liftMonic21
end Q473Plus.Effect.FiniteProof.Lift19
