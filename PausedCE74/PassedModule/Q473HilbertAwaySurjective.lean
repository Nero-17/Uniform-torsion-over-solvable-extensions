import Q473HilbertPrincipalInverse
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial

theorem hilbertAwaySurjective473 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K) :
    ∃ f : Localization.Away g →+* (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g),
      Function.Surjective f := by
  let q := Ideal.Quotient.mk (chartIdeal E g)
  let r := q.comp (rename (some : B ⊕ T → Option (B ⊕ T))).toRingHom
  have hu : IsUnit (r g) := (hilbertPrincipalInverse473 E g).2.1
  let f : Localization.Away g →+* (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) :=
    IsLocalization.Away.lift g (g := r) hu
  let a := algebraMap (MvPolynomial (B ⊕ T) K) (Localization.Away g)
  have hf (t : MvPolynomial (B ⊕ T) K) : f (a t) = q (rename some t) :=
    IsLocalization.Away.lift_eq g (g := r) hu t
  have hx : f (IsLocalization.Away.invSelf g) = q (X none) := by
    apply (hilbertPrincipalInverse473 E g).2.2
    change f _ * q (rename some g) = 1
    rw [← hf, ← map_mul, mul_comm]
    change f (algebraMap _ (Localization.Away g) g * IsLocalization.Away.invSelf g) = 1
    rw [IsLocalization.Away.mul_invSelf, map_one]
  refine ⟨f, ?_⟩
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  change ∃ z, f z = q p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨a (C c), by rw [hf, rename_C]⟩
  | add p t hp ht =>
    obtain ⟨u, hu'⟩ := hp
    obtain ⟨v, hv⟩ := ht
    exact ⟨u + v, by rw [map_add, map_add, hu', hv]⟩
  | mul_X p i hp =>
    obtain ⟨u, hu'⟩ := hp
    cases i with
    | none => exact ⟨u * IsLocalization.Away.invSelf g, by rw [map_mul, map_mul, hu', hx]⟩
    | some i => exact ⟨u * a (X i), by rw [map_mul, map_mul, hu', hf, rename_X]⟩

#print axioms hilbertAwaySurjective473
end Q473Plus.Effect.FiniteProof.Strat23Support
