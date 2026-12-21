import CadClosure

namespace Q473Plus.CadClosure

variable {F L E Ω D M : Type} [Field F] [Field L] [Field E] [Field Ω]
    [Field D] [Field M] [Algebra F L] [Algebra E Ω] [Algebra D M]
    (base : F ≃+* E) (e : L ≃+* Ω)
    (he : ∀ x, e (algebraMap F L x) = algebraMap E Ω (base x))

theorem transport_trans473 (c : E ≃+* D) (f : Ω ≃+* M)
    (hf : ∀ x, f (algebraMap E Ω x) = algebraMap D M (c x))
    (s : L ≃ₐ[F] L) :
    transport c f hf (transport base e he s) =
      transport (base.trans c) (e.trans f)
        (fun x => (congrArg f (he x)).trans (hf (base x))) s := by
  ext x
  rfl

theorem transport_reverse473
    (hi : ∀ x, e.symm (algebraMap E Ω x) = algebraMap F L (base.symm x))
    (s : L ≃ₐ[F] L) :
    transport base.symm e.symm hi (transport base e he s) = s := by
  ext x
  change e.symm (e (s (e.symm (e x)))) = s x
  rw [e.symm_apply_apply, e.symm_apply_apply]

theorem transport_mul473 (s t : L ≃ₐ[F] L) :
    transport base e he (s * t) = transport base e he s * transport base e he t := by
  ext x
  change e (s (t (e.symm x))) = e (s (e.symm (e (t (e.symm x)))))
  rw [e.symm_apply_apply]

theorem transport_inv473 (s : L ≃ₐ[F] L) :
    transport base e he s⁻¹ = (transport base e he s)⁻¹ := by
  ext x
  rfl

theorem transport_change473 (f : L ≃+* Ω)
    (hf : ∀ x, f (algebraMap F L x) = algebraMap E Ω (base x)) :
    ∃ u : Ω ≃ₐ[E] Ω, ∀ s : L ≃ₐ[F] L,
      transport base f hf s = u * transport base e he s * u⁻¹ := by
  let u : Ω ≃ₐ[E] Ω := { e.symm.trans f with
    commutes' := by
      intro x
      obtain ⟨y, rfl⟩ := base.surjective x
      change f (e.symm (algebraMap E Ω (base y))) = _
      rw [← he, e.symm_apply_apply, hf, he] }
  refine ⟨u, ?_⟩
  intro s
  ext x
  change f (s (f.symm x)) = f (e.symm (e (s (e.symm (e (f.symm x))))))
  rw [e.symm_apply_apply, e.symm_apply_apply]

theorem transport_range473 {G : Type*} (ρ : (Ω ≃ₐ[E] Ω) → G) :
    Set.range (ρ ∘ transport base e he) = Set.range ρ := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨transport base e he s, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := transport_surjective base e he s
    exact ⟨t, rfl⟩

end Q473Plus.CadClosure
