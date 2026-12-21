import TateNative94Equality
namespace Q473Plus.Effect.RankTables
variable {G B C : Type} [Group G] [Group B] [Group C]
  (q : G →* B) (ρ : G →* C) (f : B ≃* ρ.range)
  (hf : ∀ s, f (q s) = ρ.rangeRestrict s)

include hf in
theorem mapImage95 (J : Subgroup G) :
    (J.map q).map f.toMonoidHom = J.map ρ.rangeRestrict := by
  apply SetLike.ext
  intro y
  constructor
  · rintro ⟨b, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, (hf s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨q s, ⟨s, hs, rfl⟩, hf s⟩

include hf in
theorem memImage95 (J : Subgroup G) (b : B) :
    f b ∈ J.map ρ.rangeRestrict ↔ b ∈ J.map q := by
  rw [← mapImage95 q ρ f hf J]
  constructor
  · rintro ⟨c, hc, hcb⟩
    exact f.injective hcb ▸ hc
  · intro hb
    exact ⟨b, hb, rfl⟩
end Q473Plus.Effect.RankTables
