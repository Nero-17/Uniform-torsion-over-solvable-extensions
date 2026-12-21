import CadPrincipalKernelCompare

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

set_option maxHeartbeats 1200000 in
theorem cad_principal_degree_tower {g d : ℕ} (i : Member g d)
    {A : Type*} [CommRing A] (f : A)
    {L : Type} [Field L] [NumberField L]
    (res : A →+* L) (surj : Function.Surjective res)
    (ev : A →+* i.K) (incl : L →+* i.K)
    (compat : ∀ x, incl (res x) = ev x) (hf : ev f ≠ 0)
    (E : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L E]
    (base : i.K ≃+* ↥E) (overBase : ∀ z, base (incl z) = algebraMap L E z) :
    ∃ u : Localization.Away f →+* L,
      Function.Surjective u ∧
      (∀ x : A, u (algebraMap A (Localization.Away f) x) = res x) ∧
      (∀ (M : Type) [Field M] (j : L →+* M),
        RingHom.ker (j.comp u) = RingHom.ker (incl.comp u) ∧
        Nonempty ((Localization.Away f ⧸ RingHom.ker (j.comp u)) ≃+* L)) ∧
      Module.finrank ℚ L ≤ d ∧
      Module.finrank ℚ L * Module.finrank L E = Module.finrank ℚ i.K ∧
      0 < (cadForgetBase25 E).range.index ∧
      Module.finrank ℚ L * (cadForgetBase25 E).range.index ≤ d := by
  obtain ⟨u, hs, hu, _, _, hq, _, hp, hi, _⟩ :=
    cad_principal_kernel_compare i f res surj ev incl compat hf E base overBase
  let qbase : i.K ≃ₐ[ℚ] ↥E := { base with
    commutes' := fun z => DFunLike.congr_fun
      (Subsingleton.elim (base.toRingHom.comp (algebraMap ℚ i.K))
        (algebraMap ℚ ↥E)) z }
  have tower : Module.finrank ℚ L * Module.finrank L E = Module.finrank ℚ i.K :=
    (Module.finrank_mul_finrank ℚ L ↥E).trans qbase.toLinearEquiv.finrank_eq.symm
  refine ⟨u, hs, hu, ?_, (Q473Plus.cad_member_fiber_degree i E base).1, tower, hp, ?_⟩
  · intro M _ j
    have hker := (cad_ker_comp_field25 u j).trans (cad_ker_comp_field25 u incl).symm
    refine ⟨hker, ?_⟩
    rw [hker]
    exact hq
  · exact (Nat.mul_le_mul_left _ hi).trans (tower.le.trans i.degree)

end Q473Plus.Cad
