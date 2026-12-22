import Q473Plus.Effect.SpanNormalized
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Module
variable {R I k Ω W : Type} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup W] [Module Ω W] [FiniteDimensional Ω W] {l r : ℕ}

theorem frame_of_span_test (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ I) (Fin r)) (x : I → Ω)
    (pass : holds c (spanTest one a) x)
    (rank : finrank Ω W = r)
    (sections : (Fin r → Ω) →ₗ[Ω] W)
    (restrict : ∀ h, sections h = 0 → ∀ y : Fin r → Ω,
      (∀ i, aeval y ((a i).poly (familyCoeff c x)) = 0) → ∑ i, h i * y i = 0) :
    ∃ f : W ≃ₗ[Ω] (Fin r → Ω), ∀ h, f (sections h) = h := by
  have inj : Function.Injective sections := by
    intro u v huv
    by_contra h
    obtain ⟨y,hy,ne⟩ := (spanTest_spec c one a x).mp pass (u-v) (sub_ne_zero.mpr h)
    exact ne (restrict (u-v) (by rw [map_sub,huv,sub_self]) y hy)
  have bij : Function.Surjective sections :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank Ω (Fin r → Ω) = finrank Ω W by simp [rank])).mp inj
  let e := LinearEquiv.ofBijective sections ⟨inj,bij⟩
  exact ⟨e.symm,fun h => e.symm_apply_apply h⟩
end Q473Plus.Effect.Atlas.Query

