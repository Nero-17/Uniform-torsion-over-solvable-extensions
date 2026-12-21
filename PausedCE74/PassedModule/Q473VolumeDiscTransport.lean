import Vol473DiscAtlas
namespace Q473Plus.Cad

theorem volume_disc_transport {C D S : Type} {σ : Equiv.Perm D} {τ : Equiv.Perm S}
    {e deg : C → ℕ} (E : D ≃ S) (commute : ∀ x, E (σ x) = τ (E x))
    (atlas : Vol473DiscAtlas τ e deg) : Vol473DiscAtlas σ e deg := by
  obtain ⟨Y, top, B, b, π, c, s, hb, hn, hc, proj, lift⟩ := atlas
  refine ⟨Y, top, B, b, π, c, E.trans s, hb, hn, hc, proj, ?_⟩
  intro a
  obtain ⟨g, hg, start, finish, path⟩ := lift (E a)
  refine ⟨g, hg, start, ?_, path⟩
  change g 1 = (s (E (σ a))).val
  rw [commute, finish]
#print axioms volume_disc_transport
end Q473Plus.Cad
