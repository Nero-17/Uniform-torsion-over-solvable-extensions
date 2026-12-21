import CadInvariantAwayPack
import CadOrbitProduct25

namespace Q473Plus.Cad
open MvPolynomial

theorem orbit_invariant_away2970
    {K L R G : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [Group G] [_root_.Finite G]
    (I : Ideal R) (act : G → (R ⧸ I) ≃ₐ[K] (R ⧸ I))
    (x : R →ₐ[K] L) (hx : ∀ z ∈ I, x z = 0)
    (y : quotientInvariants25 I act →ₐ[K] K)
    (hy : ∀ a, algebraMap K L (y a) = quotientInvariantEval25 I act x hx a)
    (v : G → L) (hv : regularFree25 v)
    (coord : G → R ⧸ I)
    (move : ∀ g j, act g (coord j) = coord (g * j))
    (value : ∀ j, Ideal.Quotient.liftₐ I x hx (coord j) = v j) :
    ∃ P : MvPolynomial G K,
      (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
        regularFreeSpec25 G K ∧
      ∃ d : quotientInvariants25 I act, d.val = aeval coord P ∧
        quotientInvariantEval25 I act x hx d ≠ 0 ∧
        ∃ z : Localization.Away d →ₐ[K] K,
          ∀ a : quotientInvariants25 I act,
            z (algebraMap (quotientInvariants25 I act) (Localization.Away d) a) = y a ∧
            algebraMap K L (z (algebraMap (quotientInvariants25 I act)
              (Localization.Away d) a)) = quotientInvariantEval25 I act x hx a := by
  obtain ⟨P, fixed, inside, nz⟩ := regularFree_orbit_product25 (K := K) v hv
  have inv (g : G) : act g (aeval coord P) = aeval coord P := by
    have eq : (act g).toAlgHom.comp (aeval coord) =
        (aeval coord).comp (rename (fun j : G => g * j) : MvPolynomial G K →ₐ[K] _) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, aeval_X, rename_X]
      exact move g j
    exact (DFunLike.congr_fun eq P).trans (congrArg (aeval coord) (fixed g))
  let d : quotientInvariants25 I act := ⟨aeval coord P, inv⟩
  have eq : (Ideal.Quotient.liftₐ I x hx).comp (aeval coord) =
      (aeval v : MvPolynomial G K →ₐ[K] L) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, aeval_X]
    exact value j
  have hd : quotientInvariantEval25 I act x hx d ≠ 0 := by
    intro h
    exact nz ((DFunLike.congr_fun eq P).symm.trans h)
  exact ⟨P, inside, d, rfl, hd, invariant_away_descent2970 I act x hx y hy d hd⟩

end Q473Plus.Cad
