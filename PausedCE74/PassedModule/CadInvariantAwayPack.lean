import CadQuotEval25

namespace Q473Plus.Cad

theorem invariant_away_descent2970
    {K L R G : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [Group G]
    (I : Ideal R) (act : G → (R ⧸ I) ≃ₐ[K] (R ⧸ I))
    (x : R →ₐ[K] L) (hx : ∀ z ∈ I, x z = 0)
    (y : quotientInvariants25 I act →ₐ[K] K)
    (hy : ∀ a, algebraMap K L (y a) = quotientInvariantEval25 I act x hx a)
    (P : quotientInvariants25 I act)
    (nonzero : quotientInvariantEval25 I act x hx P ≠ 0) :
    ∃ z : Localization.Away P →ₐ[K] K,
      ∀ a : quotientInvariants25 I act,
        z (algebraMap (quotientInvariants25 I act) (Localization.Away P) a) = y a ∧
        algebraMap K L (z (algebraMap (quotientInvariants25 I act)
          (Localization.Away P) a)) = quotientInvariantEval25 I act x hx a := by
  have nz : y P ≠ 0 := by
    intro h
    apply nonzero
    rw [← hy, h, map_zero]
  have unit : IsUnit (y.toRingHom P) := isUnit_iff_ne_zero.mpr nz
  let extend : Localization.Away P →+* K :=
    IsLocalization.Away.lift P unit
  have agree (a : quotientInvariants25 I act) :
      extend (algebraMap (quotientInvariants25 I act) (Localization.Away P) a) = y a := by
    unfold extend
    simp
  let z : Localization.Away P →ₐ[K] K :=
    { extend with
      commutes' := by
        intro c
        rw [IsScalarTower.algebraMap_apply K (quotientInvariants25 I act)
          (Localization.Away P)]
        exact (agree (algebraMap K (quotientInvariants25 I act) c)).trans (y.commutes c) }
  refine ⟨z, fun a => ⟨agree a, ?_⟩⟩
  exact (congrArg (algebraMap K L) (agree a)).trans (hy a)

end Q473Plus.Cad
