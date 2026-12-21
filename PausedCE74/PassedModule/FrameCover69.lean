import CompactCover66

namespace Q473Plus.Effect.RankTables
open scoped commutatorElement

/-- A descended fibre and its restriction are compared in one integral frame.
The image in the original frame is transported by the same change of basis. -/
theorem frame_cover69 {G K M X : Type*} [Group G] [Group K] [Group M]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    (res : K →* G) (hr : Continuous res)
    (τ : G →* M) (hc : Continuous τ) (ρ : K →* M)
    (e : M ≃* M) (frame : ∀ b, τ (res b) = e (ρ b))
    (D : ℕ → Subgroup M) (A : ℕ → Subgroup G)
    (d0 : D 0 = ρ.range.map e.toMonoidHom) (a0 : A 0 = res.range)
    (ds : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup M).topologicalClosure)
    (step : ∀ n, A (n+1) = (⁅A n, A n⁆ : Subgroup G).topologicalClosure)
    (S : Set X) (act : M → X → X)
    (stable : ∀ b, Set.MapsTo (act (e (ρ b))) S S) :
    res.range.map τ = ρ.range.map e.toMonoidHom ∧
    ρ.range.map e.toMonoidHom ≤ τ.range ∧
    IsCompact (↑(ρ.range.map e.toMonoidHom) : Set M) ∧
    ∀ h, D h ≤ ρ.range.map e.toMonoidHom ∧
      (∀ z ∈ D h, ∃ b ∈ A h, b ∈ res.range ∧ τ b = z ∧ Set.MapsTo (act (τ b)) S S) ∧
      (∀ b ∈ (D h).comap τ, Set.MapsTo (act (τ b)) S S) := by
  have image : res.range.map τ = ρ.range.map e.toMonoidHom := by
    apply le_antisymm
    · rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
      exact ⟨ρ b,⟨b,rfl⟩,(frame b).symm⟩
    · rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
      exact ⟨res b,⟨b,rfl⟩,frame b⟩
  refine ⟨image, ?_, compact_cover66 τ hc res.range (isCompact_range hr).isClosed
    (ρ.range.map e.toMonoidHom) image D A d0 a0 ds step S act ?_⟩
  · rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨res b,frame b⟩
  · rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
    exact stable b

#print axioms frame_cover69
end Q473Plus.Effect.RankTables
