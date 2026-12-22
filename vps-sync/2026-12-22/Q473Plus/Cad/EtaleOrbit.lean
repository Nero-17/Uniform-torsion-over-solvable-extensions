import Mathlib

namespace Q473Plus.Cad

theorem etale_orbit_label {K k A G : Type} [Field K] [Field k] [Algebra K k]
    [CommRing A] [Algebra K A] [Group G] [MulAction G (A →ₐ[K] k)]
    (J : Subgroup G) (y : A →ₐ[K] k) (τ : (k ≃ₐ[K] k) →* G)
    (trans : ∀ z, ∃ g : G, g • y = z)
    (stab : ∀ g : G, g ∈ J ↔ g • y = y)
    (action : ∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = τ ω • y) :
    ∃ esc : (A →ₐ[K] k) ≃ (G ⧸ J), esc y = ((1 : G) : G ⧸ J) ∧
      ∀ ω : k ≃ₐ[K] k, esc (ω.toAlgHom.comp y) = (τ ω : G) • ((1 : G) : G ⧸ J) := by
  classical
  choose r hr using trans
  let label : (A →ₐ[K] k) → G ⧸ J := fun z => QuotientGroup.mk (r z)
  have same (g h : G) : (QuotientGroup.mk g : G ⧸ J) = QuotientGroup.mk h ↔
      g • y = h • y := by
    rw [QuotientGroup.eq, stab, mul_smul]
    constructor
    · intro e
      exact (congrArg (fun z : A →ₐ[K] k => g • z) e.symm).trans
        (smul_inv_smul g (h • y))
    · intro e
      rw [← e, inv_smul_smul]
  have orbit (g : G) : label (g • y) = QuotientGroup.mk g :=
    (same _ _).mpr (hr _)
  have bij : Function.Bijective label := by
    constructor
    · intro z w h
      exact (hr z).symm.trans (((same (r z) (r w)).mp h).trans (hr w))
    · intro q
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g • y, orbit g⟩
  refine ⟨Equiv.ofBijective label bij, ?_, ?_⟩
  · change label y = QuotientGroup.mk (1 : G)
    simpa only [one_smul] using orbit (1 : G)
  · intro ω
    change label (ω.toAlgHom.comp y) = QuotientGroup.mk (τ ω * 1)
    rw [action, orbit, mul_one]

end Q473Plus.Cad

