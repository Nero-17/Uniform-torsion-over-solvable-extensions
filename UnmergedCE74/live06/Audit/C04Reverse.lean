import CadClosureCompat

namespace Q473Plus.CadClosure

theorem c04_reverse_auto {F L E Ω : Type} [Field F] [Field L] [Field E] [Field Ω]
    [Algebra F L] [Algebra E Ω] (base : F ≃+* E) (e : L ≃+* Ω)
    (he : ∀ x, e (algebraMap F L x) = algebraMap E Ω (base x)) :
    ∃ hi : ∀ x, e.symm (algebraMap E Ω x) = algebraMap F L (base.symm x),
      ∀ s : L ≃ₐ[F] L, transport base.symm e.symm hi (transport base e he s) = s := by
  have hi (x : E) : e.symm (algebraMap E Ω x) = algebraMap F L (base.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, he, base.apply_symm_apply]
  exact ⟨hi, fun s => transport_reverse473 base e he hi s⟩

end Q473Plus.CadClosure
