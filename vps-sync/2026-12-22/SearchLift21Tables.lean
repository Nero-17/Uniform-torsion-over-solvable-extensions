import SearchLift21Read
import SearchExtend19Surj

namespace Q473Plus.Effect.FiniteProof.Lift19
open Extend19
variable {K : Type} [Field K]

abbrev Polys21 (K : Type) [Field K] (s p : ℕ) :=
  List (MvPolynomial (Fin s ⊕ Fin p) K) × List (MvPolynomial (Fin s ⊕ Fin p) K)

theorem encode21 {s p : ℕ} (c : ℕ → K) (hc : Function.Surjective c)
    (E : Polys21 K s p) :
    ∃ u : Pair21 s p, u.1.map (decodeEquation c) = E.1 ∧
      u.2.map (decodeEquation c) = E.2 := by
  have liftList (L : List (MvPolynomial (Fin s ⊕ Fin p) K)) :
      ∃ t : List (EquationCode (Fin s ⊕ Fin p)), t.map (decodeEquation c) = L := by
    induction L with
    | nil => exact ⟨[], rfl⟩
    | cons a L ih =>
      obtain ⟨u, hu⟩ := encodeEquation c hc a
      obtain ⟨t, ht⟩ := ih
      exact ⟨u :: t, by rw [List.map_cons, hu, ht]⟩
  obtain ⟨u, hu⟩ := liftList E.1
  obtain ⟨v, hv⟩ := liftList E.2
  exact ⟨(u, v), hu, hv⟩

#print axioms encode21
end Q473Plus.Effect.FiniteProof.Lift19
