import Q473Plus.Effect.FineFrames
namespace Q473Plus.Effect.Atlas.FineFrames
open Query
variable {R K k : Type} [Field K] [Field k] [Algebra K k] {p n : ℕ}
  {c : R → k} {valid : Query R (Fin p)} {orbit : Query R (Fin p ⊕ Fin p)}
  {frames : Query R (Fin p ⊕ Fin n)}
theorem fixed_of_coeff (F : FineFrames (Ω := k) c valid orbit frames)
    (σ : k ≃ₐ[K] k) (hc : ∀ i, σ (c i) = c i)
    (t : Fin p → k) (z : F.T) (ht : F.classify t z) :
    holds c orbit (Sum.elim t (σ ∘ t)) ↔ ∀ i, σ (F.point z i) = F.point z i := by
  have h := (conjugate σ c hc _ _).mpr ((F.relation t (F.point z)).mpr ⟨z,ht,rfl⟩)
  rw [aut_elim] at h
  obtain ⟨w,hw,eq⟩ := (F.relation _ _).mp h
  rw [F.equiv]
  constructor
  · rintro ⟨u,hv,hu⟩ i
    have he := (F.unique _ _ _ hw hu).trans (F.unique _ _ _ hv ht)
    exact congrFun (eq.symm.trans (congrArg F.point he)) i
  · intro hh
    have he := F.inj (eq.trans (funext hh))
    exact ⟨z,ht,he ▸ hw⟩
end Q473Plus.Effect.Atlas.FineFrames
