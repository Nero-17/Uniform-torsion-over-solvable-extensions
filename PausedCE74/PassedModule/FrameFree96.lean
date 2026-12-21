import FrameCover69
namespace Q473Plus.Effect.RankTables

theorem frame_kernel_free96 {G V T : Type*} [Group G] [Finite G]
    (ρ : G →* Equiv.Perm T)
    (kill : ∀ g, IsOfFinOrder g → ρ g = 1 → g = 1)
    (f : V → T) (onto : Function.Surjective f)
    (g : G) (fix : ∀ v, ρ g (f v) = f v) : g = 1 := by
  apply kill g (isOfFinOrder_of_finite g)
  apply Equiv.ext
  intro t
  obtain ⟨v,rfl⟩ := onto t
  exact fix v

theorem level_three_frame_free96 {G T : Type*} [Group G] [Finite G]
    {n : ℕ} [AddCommGroup T] [Module (ZMod 3) T]
    (ρ : G →* Equiv.Perm T)
    (kill : ∀ g, IsOfFinOrder g → ρ g = 1 → g = 1)
    (f : (Fin n → ZMod 3) ≃ₗ[ZMod 3] T)
    (g : G) (fix : ∀ v, ρ g (f v) = f v) : g = 1 :=
  frame_kernel_free96 ρ kill f f.surjective g fix

#print axioms level_three_frame_free96
end Q473Plus.Effect.RankTables
