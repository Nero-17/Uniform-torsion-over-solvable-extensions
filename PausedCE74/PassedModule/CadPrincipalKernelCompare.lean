import CadPrincipalMember25

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem cad_ker_comp_field25 {R L K : Type*} [CommRing R] [Field L] [Field K]
    (u : R →+* L) (j : L →+* K) : RingHom.ker (j.comp u) = RingHom.ker u := by
  ext x
  change j (u x) = 0 ↔ u x = 0
  constructor
  · intro h
    exact j.injective (h.trans (map_zero j).symm)
  · intro h
    rw [h, map_zero]

theorem cad_principal_kernel_compare {g d : ℕ} (i : Member g d)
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
      base.toRingHom.comp (incl.comp u) = (algebraMap L E).comp u ∧
      RingHom.ker (incl.comp u) = RingHom.ker ((algebraMap L E).comp u) ∧
      Nonempty ((Localization.Away f ⧸ RingHom.ker (incl.comp u)) ≃+* L) ∧
      Nonempty ((Localization.Away f ⧸ RingHom.ker ((algebraMap L E).comp u)) ≃+* L) ∧
      0 < (cadForgetBase25 E).range.index ∧
      (cadForgetBase25 E).range.index ≤ Module.finrank L E ∧ Module.finrank L E ≤ d := by
  obtain ⟨u, hs, hq, hu, _, _, _, hp, hi, he⟩ :=
    cad_principal_member25 i f res surj ev incl compat hf E base overBase
  refine ⟨u, hs, hu, ?_, ?_, ?_, ?_, hp, hi, he⟩
  · exact RingHom.ext (fun x => overBase (u x))
  · exact (cad_ker_comp_field25 u incl).trans (cad_ker_comp_field25 u (algebraMap L E)).symm
  · rw [cad_ker_comp_field25]
    exact hq
  · rw [cad_ker_comp_field25]
    exact hq

end Q473Plus.Cad
