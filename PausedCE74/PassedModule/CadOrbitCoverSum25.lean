import CadOrbitCoverPoint25
import CadQuotEval25

namespace Q473Plus.Cad
open MvPolynomial

-- The second block of the frame chart supplies the free coordinates.
theorem regularFree_cover_sum25 (G K : Type) [Group G] [_root_.Finite G]
    [Field K] [Infinite K] :
    ∃ T : Finset (MvPolynomial G K),
      ∀ {L : Type} [Field L] [Algebra K L]
        (I : Ideal (MvPolynomial (G ⊕ G) K))
        (act : G → (MvPolynomial (G ⊕ G) K ⧸ I) ≃ₐ[K] (MvPolynomial (G ⊕ G) K ⧸ I))
        (u v : G → L) (hx : ∀ f ∈ I, aeval (Sum.elim u v) f = 0),
        regularFree25 v →
        (∀ g j : G, act g (Ideal.Quotient.mk I (X (Sum.inr j))) =
          Ideal.Quotient.mk I (X (Sum.inr (g * j)))) →
        ∃ P ∈ T,
          (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
            regularFreeSpec25 G K ∧
          ∃ d : quotientInvariants25 I act,
            d.val = aeval (fun j : G => Ideal.Quotient.mk I (X (Sum.inr j))) P ∧
            quotientInvariantEval25 I act (aeval (Sum.elim u v)) hx d ≠ 0 := by
  obtain ⟨T, chooseP⟩ := regularFree_cover_point25 G K
  refine ⟨T, ?_⟩
  intro L _ _ I act u v hx hv move
  let coord : G → MvPolynomial (G ⊕ G) K ⧸ I :=
    fun j => Ideal.Quotient.mk I (X (Sum.inr j))
  let ev := Ideal.Quotient.liftₐ I (aeval (Sum.elim u v)) hx
  have value : ∀ j : G, ev (aeval coord (X j : MvPolynomial G K)) = v j := by
    intro j
    rw [aeval_X]
    change aeval (Sum.elim u v) (X (Sum.inr j) : MvPolynomial (G ⊕ G) K) = v j
    rw [aeval_X]
    rfl
  have shift : ∀ g j : G, act g (aeval coord (X j : MvPolynomial G K)) =
      aeval coord (X (g * j) : MvPolynomial G K) := by
    intro g j
    rw [aeval_X, aeval_X]
    exact move g j
  obtain ⟨P, hp, hs, fixed, nz⟩ := chooseP v hv (aeval coord) ev act value shift
  exact ⟨P, hp, hs, ⟨aeval coord P, fixed⟩, rfl, nz⟩

end Q473Plus.Cad
