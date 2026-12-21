import Q473Tate5

namespace Q473Plus.Cad.TateFrame

variable {V T W : Type*} [AddCommGroup V] [Module (ZMod 3) V]
  [AddCommGroup T] [Module (ZMod 3) T] [One W]

/-- A multiplicative-valued pairing has trivial left and right radicals. -/
def fiberNondegenerate {U : Type*} [Zero U] (pair : U → U → W) : Prop :=
  (∀ x, (∀ y, pair x y = 1) → x = 0) ∧
  (∀ y, (∀ x, pair x y = 1) → y = 0)

theorem fiberNondegenerate_iff (pair : T → T → W) (m : V ≃ₗ[ZMod 3] T) :
    fiberNondegenerate (frameWeilPullback pair m) ↔ fiberNondegenerate pair := by
  constructor
  · rintro ⟨left, right⟩
    constructor
    · intro a ha
      obtain ⟨x, rfl⟩ := m.surjective a
      have hx := left x (fun y => ha (m y))
      rw [hx, map_zero]
    · intro b hb
      obtain ⟨y, rfl⟩ := m.surjective b
      have hy := right y (fun x => hb (m x))
      rw [hy, map_zero]
  · rintro ⟨left, right⟩
    constructor
    · intro x hx
      apply m.injective
      rw [map_zero]
      apply left
      intro b
      obtain ⟨y, rfl⟩ := m.surjective b
      exact hx y
    · intro y hy
      apply m.injective
      rw [map_zero]
      apply right
      intro a
      obtain ⟨x, rfl⟩ := m.surjective a
      exact hy x

theorem fiberNondegenerate_reframe (pair : T → T → W) (m : V ≃ₗ[ZMod 3] T)
    (g : V ≃ₗ[ZMod 3] V) :
    fiberNondegenerate (frameWeilPullback pair (g.symm.trans m)) ↔
      fiberNondegenerate (frameWeilPullback pair m) :=
  (fiberNondegenerate_iff pair (g.symm.trans m)).trans
    (fiberNondegenerate_iff pair m).symm

end Q473Plus.Cad.TateFrame
