import Mathlib

namespace Q473

theorem s11_2650_transport {I L G : Type*}
    (F : I → Set L) (LH : Set L) (act : G → Equiv.Perm I) (H : Set G)
    (e : G → L ≃ L)
    (factor : ∀ g ∈ H, ∀ i, e g '' F i = F (act g i))
    (stable : ∀ g ∈ H, e g '' LH = LH) :
    ∀ g ∈ H, ∀ i, F (act g i) ⊆ LH ↔ F i ⊆ LH := by
  intro g hg i
  rw [← factor g hg i]
  constructor
  · intro sub x hx
    have h : e g x ∈ LH := sub ⟨x, hx, rfl⟩
    rw [← stable g hg] at h
    obtain ⟨y, hy, he⟩ := h
    exact (e g).injective he ▸ hy
  · intro sub z hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [← stable g hg]
    exact ⟨x, sub hx, rfl⟩

end Q473
