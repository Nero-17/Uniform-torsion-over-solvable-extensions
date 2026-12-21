import CadNonNormal25

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem cad_principal_member25 {g d : ℕ} (i : Member g d)
    {A : Type*} [CommRing A] (f : A)
    {L : Type} [Field L] [NumberField L]
    (res : A →+* L) (surj : Function.Surjective res)
    (ev : A →+* i.K) (incl : L →+* i.K)
    (compat : ∀ x, incl (res x) = ev x) (hf : ev f ≠ 0)
    (E : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L E]
    (base : i.K ≃+* ↥E) (overBase : ∀ z, base (incl z) = algebraMap L E z) :
    ∃ u : Localization.Away f →+* L,
      Function.Surjective u ∧
      Nonempty ((Localization.Away f ⧸ RingHom.ker u) ≃+* L) ∧
      (∀ x : A, u (algebraMap A (Localization.Away f) x) = res x) ∧
      (∀ x : A, algebraMap L E (u (algebraMap A (Localization.Away f) x)) = base (ev x)) ∧
      (∀ x : A, u (algebraMap A (Localization.Away f) x) = 0 ↔ ev x = 0) ∧
      Module.finrank ℚ L ≤ d ∧ 0 < (cadForgetBase25 E).range.index ∧
      (cadForgetBase25 E).range.index ≤ Module.finrank L E ∧ Module.finrank L E ≤ d := by
  have hres : res f ≠ 0 := by
    intro h
    exact hf (by rw [← compat, h, map_zero])
  let u : Localization.Away f →+* L :=
    IsLocalization.Away.lift f (g := res) (isUnit_iff_ne_zero.mpr hres)
  have hu : ∀ x : A, u (algebraMap A (Localization.Away f) x) = res x := by
    intro x
    simp [u, IsLocalization.Away.lift]
  have hs : Function.Surjective u := by
    intro z
    obtain ⟨x, rfl⟩ := surj z
    exact ⟨_, hu x⟩
  obtain ⟨hl, he⟩ := Q473Plus.cad_member_fiber_degree i E base
  obtain ⟨hp, hi⟩ := cadForgetBase25_index E
  refine ⟨u, hs, ⟨RingHom.quotientKerEquivOfSurjective u hs⟩, hu, ?_, ?_, hl, hp, hi, he⟩
  · intro x
    rw [hu, ← compat, overBase]
  · intro x
    rw [hu, ← compat]
    constructor
    · intro h
      rw [h, map_zero]
    · intro h
      exact incl.injective (h.trans (map_zero incl).symm)

end Q473Plus.Cad
