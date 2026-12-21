import CadOrbitInvariantAway

namespace Q473Plus.Cad
open MvPolynomial

theorem sum_orbit_away2970
    {K L G : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [Group G] [_root_.Finite G]
    (I : Ideal (MvPolynomial (G ⊕ G) K))
    (act : G → (MvPolynomial (G ⊕ G) K ⧸ I) ≃ₐ[K] (MvPolynomial (G ⊕ G) K ⧸ I))
    (pull : ∀ g i, act g (Ideal.Quotient.mk I (X i)) =
      Ideal.Quotient.mk I (X (Sum.map (fun j => g * j) (fun j => g * j) i)))
    (u v : G → L) (hv : regularFree25 v)
    (hx : ∀ f ∈ I, aeval (Sum.elim u v) f = 0)
    (y : quotientInvariants25 I act →ₐ[K] K)
    (hy : ∀ a : quotientInvariants25 I act, ∀ f : MvPolynomial (G ⊕ G) K,
      Ideal.Quotient.mk I f = a.val → algebraMap K L (y a) = aeval (Sum.elim u v) f) :
    ∃ P : MvPolynomial G K,
      (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
        regularFreeSpec25 G K ∧
      ∃ d : quotientInvariants25 I act,
        d.val = aeval (fun j : G => Ideal.Quotient.mk I (X (Sum.inr j))) P ∧
        quotientInvariantEval25 I act (aeval (Sum.elim u v)) hx d ≠ 0 ∧
        ∃ z : Localization.Away d →ₐ[K] K,
          ∀ a : quotientInvariants25 I act,
            z (algebraMap (quotientInvariants25 I act) (Localization.Away d) a) = y a ∧
            algebraMap K L (z (algebraMap (quotientInvariants25 I act)
              (Localization.Away d) a)) =
                quotientInvariantEval25 I act (aeval (Sum.elim u v)) hx a := by
  refine orbit_invariant_away2970 I act (aeval (Sum.elim u v)) hx y ?_ v hv
    (fun j => Ideal.Quotient.mk I (X (Sum.inr j))) ?_ ?_
  · intro a
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective a.val
    change algebraMap K L (y a) =
      Ideal.Quotient.liftₐ I (aeval (Sum.elim u v)) hx a.val
    rw [← hf]
    exact hy a f hf
  · intro g j
    exact pull g (Sum.inr j)
  · intro j
    change aeval (Sum.elim u v) (X (Sum.inr j) : MvPolynomial (G ⊕ G) K) = v j
    exact aeval_X (Sum.elim u v) (Sum.inr j)

end Q473Plus.Cad
