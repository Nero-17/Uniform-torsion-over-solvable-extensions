import Q473StrataOpenRigid
namespace Q473Plus.Effect.FiniteProof.Strat23Support
set_option backward.isDefEq.respectTransparency false

theorem chartOpenLocalization24 {R C : Type} [CommRing R] [CommRing C] [Algebra R C]
    (Q : R) (hq : IsUnit (algebraMap R C Q))
    (h : C →ₐ[R] Localization.Away Q)
    (rigid : ∀ f : C →ₐ[R] C, f = AlgHom.id R C) :
    IsLocalization.Away Q C := by
  let v : Localization.Away Q →ₐ[R] C :=
    { IsLocalization.Away.lift (S := Localization.Away Q) Q (g := algebraMap R C) hq with
      commutes' := fun a => IsLocalization.Away.lift_eq (S := Localization.Away Q) Q (g := algebraMap R C) hq a }
  have hv : Function.LeftInverse h v := by
    intro x
    obtain ⟨⟨a,s⟩,hx⟩ := IsLocalization.surj (Submonoid.powers Q) x
    have hs : IsUnit (algebraMap R (Localization.Away Q) s.val) :=
      IsLocalization.map_units (Localization.Away Q) s
    apply hs.mul_left_inj.mp
    calc
      _ = (h.comp v) (x * algebraMap R (Localization.Away Q) s.val) := by
        simp only [map_mul,AlgHom.commutes,AlgHom.comp_apply]
      _ = (h.comp v) (algebraMap R (Localization.Away Q) a) := congrArg (h.comp v) hx
      _ = _ := ((h.comp v).commutes a).trans hx.symm
  have hh : Function.RightInverse h v := by
    intro x
    exact DFunLike.congr_fun (rigid (v.comp h)) x
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers Q)
    (AlgEquiv.ofBijective v ⟨hv.injective,hh.surjective⟩)
end Q473Plus.Effect.FiniteProof.Strat23Support
