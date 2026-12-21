import TateNative95Map
namespace Q473Plus.Effect.RankTables
variable {G B C : Type} [Group G] [Group B] [Group C]
  (q : G →* B) (ρ : G →* C) (f : B ≃* ρ.range)
  (hf : ∀ s, f (q s) = ρ.rangeRestrict s)

include hf in
theorem indexImage95 (J : Subgroup G) :
    (J.map q).index = (J.map ρ.rangeRestrict).index := by
  let F : (B ⧸ J.map q) → (ρ.range ⧸ J.map ρ.rangeRestrict) :=
    Quotient.lift (fun b : B => (QuotientGroup.mk (f b) : ρ.range ⧸ J.map ρ.rangeRestrict)) (by
      intro b c h
      apply QuotientGroup.eq.mpr
      rw [← map_inv, ← map_mul]
      have he : (QuotientGroup.mk b : B ⧸ J.map q) = QuotientGroup.mk c :=
        Quotient.sound h
      exact (memImage95 q ρ f hf J (b⁻¹ * c)).mpr (QuotientGroup.eq.mp he))
  have hi : Function.Injective F := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro b c h
    change (QuotientGroup.mk (f b) : ρ.range ⧸ J.map ρ.rangeRestrict) = QuotientGroup.mk (f c) at h
    apply QuotientGroup.eq.mpr
    apply (memImage95 q ρ f hf J (b⁻¹ * c)).mp
    rw [map_mul, map_inv]
    exact QuotientGroup.eq.mp h
  have hs : Function.Surjective F := by
    intro y
    refine Quotient.inductionOn y ?_
    intro c
    obtain ⟨b, rfl⟩ := f.surjective c
    exact ⟨QuotientGroup.mk b, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective F ⟨hi, hs⟩)
end Q473Plus.Effect.RankTables
