import Q473Plus.Effect.FineKernel

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.PrimeBridge

variable {K : Type} [Field K] (A : AbelianVariety K) {G : Type} [AddCommGroup G]

theorem fixed_fine_kernel {E : Type} [Ring E] (u : ℕ)
    (factor : ∀ y : ↥(geometricEndRing A),
      (∀ x : A.Points, (3:ℕ)^u • x = 0 → y.val x = 0) →
      ∃ z : ↥(geometricEndRing A), ∀ x : A.Points, z.val ((3:ℕ)^u • x) = y.val x)
    (e : ↥(division A.Points (3^u)) ≃+ G × G) (identify : E ≃+* ↥(geometricEndRing A))
    (ρ : E →+* AddMonoid.End (G × G))
    (compatible : ∀ y x, (e.symm (ρ y (e x))).val = (identify y).val x.val) :
    ∀ y, ρ y = 0 → ∃ z, y = (3:ℕ)^u • z := by
  intro y hy
  have vanish : ∀ x : A.Points, (3:ℕ)^u • x = 0 → (identify y).val x = 0 := by
    intro x hx
    have h := compatible y ⟨x,hx⟩
    rw [hy] at h
    exact h.symm.trans (congrArg Subtype.val (map_zero e.symm))
  obtain ⟨z,hz⟩ := factor (identify y) vanish
  refine ⟨identify.symm z,identify.injective ?_⟩
  rw [map_nsmul,identify.apply_symm_apply]
  refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
  exact (hz x).symm.trans (map_nsmul z.val ((3:ℕ)^u) x)

end Q473Plus.Effect.RankTables
