import FiniteFrame53
import Mathlib

namespace Q473Plus.Cad

/-- The frame goes from the constant level module to the three-torsion.
The values of the Weil pairing retain their own Galois action. -/
def frameWeilPullback {V T W : Type*}
    [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup T] [Module (ZMod 3) T]
    (pair : T → T → W) (m : V ≃ₗ[ZMod 3] T) (x y : V) : W :=
  pair (m x) (m y)

/-- Inverse precomposition is the left change of marking. The lift
is the same one as in the frame descent equation, with no choice of
a trivialization of the group of third roots of unity. -/
theorem frameWeilLiftCompatible {V T W Γ : Type*}
    [AddCommGroup V] [Module (ZMod 3) V]
    [AddCommGroup T] [Module (ZMod 3) T]
    [Group Γ] [MulAction Γ W]
    (pair : T → T → W) (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (equiv : ∀ (σ : Γ) (a b : T), pair (ρ σ a) (ρ σ b) = σ • pair a b)
    (m : V ≃ₗ[ZMod 3] T) (c : Γ → (V ≃ₗ[ZMod 3] V))
    (lift : ∀ σ : Γ, (c σ).symm.trans m = m.trans (ρ σ))
    (σ : Γ) (x y : V) :
    frameWeilPullback pair m ((c σ).symm x) ((c σ).symm y) =
      σ • frameWeilPullback pair m x y := by
  change frameWeilPullback pair ((c σ).symm.trans m) x y = _
  rw [lift σ]
  exact equiv σ (m x) (m y)

end Q473Plus.Cad
