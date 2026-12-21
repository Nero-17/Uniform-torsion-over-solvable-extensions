import CadFiniteCoverJoint
import CadOrbitCoverSum25

namespace Q473Plus.Cad
open MvPolynomial

theorem regularFree_cover_sum_local2970 (G K : Type) [Group G] [_root_.Finite G]
    [Field K] [Infinite K] :
    ∃ T : Finset (MvPolynomial G K),
      ∀ {L : Type} [Field L] [Algebra K L]
        (I : Ideal (MvPolynomial (G ⊕ G) K))
        (act : G → (MvPolynomial (G ⊕ G) K ⧸ I) ≃ₐ[K] (MvPolynomial (G ⊕ G) K ⧸ I))
        (u v : G → L) (hx : ∀ f ∈ I, aeval (Sum.elim u v) f = 0),
        regularFree25 v →
        (∀ g j : G, act g (Ideal.Quotient.mk I (X (Sum.inr j))) =
          Ideal.Quotient.mk I (X (Sum.inr (g * j)))) →
        ∀ y : quotientInvariants25 I act →ₐ[K] K,
        (∀ (a : quotientInvariants25 I act) (f : MvPolynomial (G ⊕ G) K),
          Ideal.Quotient.mk I f = a.val → algebraMap K L (y a) = aeval (Sum.elim u v) f) →
        ∃ P ∈ T,
          (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
            regularFreeSpec25 G K ∧
          ∃ d : quotientInvariants25 I act,
            d.val = aeval (fun j : G => Ideal.Quotient.mk I (X (Sum.inr j))) P ∧
            quotientInvariantEval25 I act (aeval (Sum.elim u v)) hx d ≠ 0 ∧
            algebraMap K L (y d) = aeval v P ∧ y d ≠ 0 ∧
            ∃ z : Localization.Away d →ₐ[K] K,
              (∀ a : quotientInvariants25 I act,
                z (algebraMap (quotientInvariants25 I act) (Localization.Away d) a) = y a) ∧
              algebraMap K L (z (algebraMap (quotientInvariants25 I act)
                (Localization.Away d) d)) = aeval v P := by
  obtain ⟨T, chooseP⟩ := regularFree_cover_sum25 G K
  refine ⟨T, ?_⟩
  intro L _ _ I act u v hx hv move y hy
  obtain ⟨P, hp, hs, d, hd, nz⟩ := chooseP I act u v hx hv move
  let ev := Ideal.Quotient.liftₐ I (aeval (Sum.elim u v)) hx
  let coord : G → MvPolynomial (G ⊕ G) K ⧸ I :=
    fun j => Ideal.Quotient.mk I (X (Sum.inr j))
  have readback : ∀ a : quotientInvariants25 I act,
      algebraMap K L (y a) = quotientInvariantEval25 I act (aeval (Sum.elim u v)) hx a := by
    intro a
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective a.val
    change algebraMap K L (y a) = ev a.val
    rw [← hf]
    exact hy a f hf
  have eq : ev.comp (aeval coord) = (aeval v : MvPolynomial G K →ₐ[K] L) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    change aeval (Sum.elim u v) (X (Sum.inr j) : MvPolynomial (G ⊕ G) K) = v j
    simp
  have val : algebraMap K L (y d) = aeval v P := by
    rw [readback]
    change ev d.val = _
    rw [hd]
    exact DFunLike.congr_fun eq P
  have ynz : y d ≠ 0 := by
    intro h
    apply nz
    rw [← readback, h, map_zero]
  obtain ⟨z, hz⟩ := invariant_away_descent2970 I act (aeval (Sum.elim u v)) hx y readback d nz
  refine ⟨P, hp, hs, d, hd, nz, val, ynz, z, fun a => (hz a).1, ?_⟩
  rw [(hz d).1]
  exact val

end Q473Plus.Cad
