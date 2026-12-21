import Q473Plus.BettiTypes

namespace Q473Plus.CadClosure

variable {F L E Ω : Type} [Field F] [Field L] [Field E] [Field Ω]
    [Algebra F L] [Algebra E Ω]

def transport (base : F ≃+* E) (e : L ≃+* Ω)
    (he : ∀ x, e (algebraMap F L x) = algebraMap E Ω (base x))
    (s : L ≃ₐ[F] L) : Ω ≃ₐ[E] Ω :=
  { (e.symm.trans s.toRingEquiv).trans e with
    commutes' := by
      intro x
      obtain ⟨y, rfl⟩ := base.surjective x
      change e (s (e.symm (algebraMap E Ω (base y)))) = _
      rw [← he, e.symm_apply_apply, s.commutes] }

theorem transport_surjective (base : F ≃+* E) (e : L ≃+* Ω)
    (he : ∀ x, e (algebraMap F L x) = algebraMap E Ω (base x)) :
    Function.Surjective (transport base e he) := by
  intro s
  have hi : ∀ x, e.symm (algebraMap E Ω x) = algebraMap F L (base.symm x) := by
    intro x
    apply e.injective
    rw [e.apply_symm_apply, he, base.apply_symm_apply]
  refine ⟨transport base.symm e.symm hi s, ?_⟩
  ext x
  change e (e.symm (s (e (e.symm x)))) = s x
  rw [e.apply_symm_apply, e.apply_symm_apply]

end Q473Plus.CadClosure
