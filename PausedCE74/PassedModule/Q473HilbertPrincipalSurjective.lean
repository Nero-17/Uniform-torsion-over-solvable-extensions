import Q473HilbertPrincipalInverse
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial
variable {K B T : Type} [Field K]

theorem hilbertPrincipalSurjective473 (E : List (MvPolynomial (B ⊕ T) K))
    (g h : MvPolynomial (B ⊕ T) K)
    (inv : Ideal.Quotient.mk (chartIdeal E g) (rename some h) *
      Ideal.Quotient.mk (chartIdeal E g) (rename some g) = 1) :
    Function.Surjective ((Ideal.Quotient.mk (chartIdeal E g)).comp
      (rename (some : B ⊕ T → Option (B ⊕ T))).toRingHom) := by
  let q := Ideal.Quotient.mk (chartIdeal E g)
  have hx : q (rename some h) = q (X none) :=
    (hilbertPrincipalInverse473 E g).2.2 _ inv
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  change ∃ a : MvPolynomial (B ⊕ T) K, q (rename some a) = q p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by rw [rename_C]⟩
  | add p r hp hr =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hr
    exact ⟨a + b, by rw [map_add, map_add, map_add, ha, hb]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    cases i with
    | none => exact ⟨a * h, by rw [map_mul, map_mul, map_mul, ha, hx]⟩
    | some i => exact ⟨a * X i, by rw [map_mul, map_mul, map_mul, ha, rename_X]⟩

theorem hilbertPrincipalOneSurjective473 (E : List (MvPolynomial (B ⊕ T) K)) :
    Function.Surjective ((Ideal.Quotient.mk (chartIdeal E 1)).comp
      (rename (some : B ⊕ T → Option (B ⊕ T))).toRingHom) :=
  hilbertPrincipalSurjective473 E 1 1 (by simp)

#print axioms hilbertPrincipalOneSurjective473
end Q473Plus.Effect.FiniteProof.Strat23Support
