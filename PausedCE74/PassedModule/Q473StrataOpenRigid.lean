import Q473StrataOpenUnit
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial

set_option maxHeartbeats 2200000

theorem chartOpenRigid24 {K σ R : Type} [Field K] [CommRing R] [Algebra K R]
    (I : Ideal (MvPolynomial (Option σ) K))
    [Algebra R (MvPolynomial (Option σ) K ⧸ I)]
    [IsScalarTower K R (MvPolynomial (Option σ) K ⧸ I)]
    (x : σ → R) (t Q : R)
    (hx : ∀ i, algebraMap R (MvPolynomial (Option σ) K ⧸ I) (x i) =
      Ideal.Quotient.mk I (X (some i)))
    (ht : algebraMap R (MvPolynomial (Option σ) K ⧸ I) t =
      Ideal.Quotient.mk I (X none) * algebraMap R (MvPolynomial (Option σ) K ⧸ I) Q)
    (hq : IsUnit (algebraMap R (MvPolynomial (Option σ) K ⧸ I) Q))
    (f : (MvPolynomial (Option σ) K ⧸ I) →ₐ[R] (MvPolynomial (Option σ) K ⧸ I)) :
    f = AlgHom.id R _ := by
  have hn : f (Ideal.Quotient.mk I (X none)) = Ideal.Quotient.mk I (X none) := by
    have eq := f.commutes t
    rw [ht, map_mul, f.commutes Q] at eq
    exact hq.mul_left_inj.mp eq
  have he : (f.restrictScalars K).comp (Ideal.Quotient.mkₐ K I) = Ideal.Quotient.mkₐ K I := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none => exact hn
    | some i =>
      change f (Ideal.Quotient.mk I (X (some i))) = Ideal.Quotient.mk I (X (some i))
      rw [← hx i, f.commutes]
  refine DFunLike.ext _ _ ?_
  intro y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact DFunLike.congr_fun he a

theorem chartOpenOverParent24 {K σ C L : Type} [Field K] [CommRing C] [CommRing L]
    [Algebra K C] [Algebra K L] (I : Ideal (MvPolynomial (Option σ) K))
    [Algebra (MvPolynomial (Option σ) K ⧸ I) C]
    [Algebra (MvPolynomial (Option σ) K ⧸ I) L]
    [IsScalarTower K (MvPolynomial (Option σ) K ⧸ I) C]
    [IsScalarTower K (MvPolynomial (Option σ) K ⧸ I) L]
    (h : C →ₐ[K] L) (u : L) (Q : MvPolynomial (Option σ) K ⧸ I)
    (hu : algebraMap (MvPolynomial (Option σ) K ⧸ I) L Q * u = 1)
    (hx : ∀ i : σ, h (algebraMap (MvPolynomial (Option σ) K ⧸ I) C (Ideal.Quotient.mk I (X (some i)))) =
      algebraMap (MvPolynomial (Option σ) K ⧸ I) L (Ideal.Quotient.mk I (X (some i))))
    (ht : h (algebraMap (MvPolynomial (Option σ) K ⧸ I) C (Ideal.Quotient.mk I (X none))) =
      (algebraMap (MvPolynomial (Option σ) K ⧸ I) L (Ideal.Quotient.mk I (X none)) * u) *
        algebraMap (MvPolynomial (Option σ) K ⧸ I) L Q) :
    Nonempty (C →ₐ[MvPolynomial (Option σ) K ⧸ I] L) := by
  let R := MvPolynomial (Option σ) K ⧸ I
  have he : (h.comp (IsScalarTower.toAlgHom K R C)).comp (Ideal.Quotient.mkₐ K I) =
      (IsScalarTower.toAlgHom K R L).comp (Ideal.Quotient.mkₐ K I) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | some i => exact hx i
    | none =>
      change h (algebraMap R C (Ideal.Quotient.mk I (X none))) =
        algebraMap R L (Ideal.Quotient.mk I (X none))
      rw [ht,mul_assoc,mul_comm u,hu,mul_one]
  refine ⟨{ toRingHom := h.toRingHom, commutes' := ?_ }⟩
  intro y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact DFunLike.congr_fun he a
end Q473Plus.Effect.FiniteProof.Strat23Support

