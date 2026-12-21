import Mathlib

namespace Q473Plus
variable {N V : Type} [DecidableEq N] [AddCommGroup V] [Module (ZMod 3) V]

noncomputable def framePair84G8 (w : V → V → ZMod 3)
    (f : (N → ZMod 3) ≃ₗ[ZMod 3] V) (x y : N → ZMod 3) : ZMod 3 :=
  w (f x) (f y)

theorem frameChange84G8 (w : V → V → ZMod 3)
    (f : (N → ZMod 3) ≃ₗ[ZMod 3] V)
    (M : (N → ZMod 3) ≃ₗ[ZMod 3] (N → ZMod 3)) (i j : N) :
    framePair84G8 w (M.trans f) (Pi.single i 1) (Pi.single j 1) =
      framePair84G8 w f (M (Pi.single i 1)) (M (Pi.single j 1)) := rfl

theorem frameGalois84G8 (w : V → V → ZMod 3)
    (f : (N → ZMod 3) ≃ₗ[ZMod 3] V)
    (σ : V ≃ₗ[ZMod 3] V) (χ : (ZMod 3)ˣ)
    (equiv : ∀ x y, w (σ x) (σ y) = χ.val * w x y) (i j : N) :
    framePair84G8 w (f.trans σ) (Pi.single i 1) (Pi.single j 1) =
      χ.val * framePair84G8 w f (Pi.single i 1) (Pi.single j 1) :=
  equiv (f (Pi.single i 1)) (f (Pi.single j 1))

theorem frameTwist84G8 (w : V → V → ZMod 3)
    (f : (N → ZMod 3) ≃ₗ[ZMod 3] V)
    (σ : V ≃ₗ[ZMod 3] V) (χ : (ZMod 3)ˣ)
    (equiv : ∀ x y, w (σ x) (σ y) = χ.val * w x y) (x y : N → ZMod 3) :
    framePair84G8 w f (((f.trans σ).trans f.symm) x) (((f.trans σ).trans f.symm) y) =
      χ.val * framePair84G8 w f x y := by
  change w (f (f.symm (σ (f x)))) (f (f.symm (σ (f y)))) = χ.val * w (f x) (f y)
  rw [f.apply_symm_apply, f.apply_symm_apply, equiv]

end Q473Plus
