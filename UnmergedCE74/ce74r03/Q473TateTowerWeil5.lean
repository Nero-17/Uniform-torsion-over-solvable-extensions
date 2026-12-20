import Q473TateActual5
import Q473TateTowerReduction

namespace Q473Plus.Cad.LevelThree
open TateFrame

theorem towerThreeWeil {g : ℕ} {Γ P W : Type*} [Group Γ] [AddCommGroup P]
    [One W] [MulAction Γ W] [Module (ZMod 3) (Fiber7.threePoints P)]
    {K A L : Type*} [Field K] [Infinite K]
    [CommRing A] [Field L] [Algebra K A] [Algebra K L] [MulAction Γ L]
    (ρ : Γ →* ((Fiber7.threePoints P) ≃ₗ[ZMod 3] (Fiber7.threePoints P)))
    (e : Marking g (Fiber7.threePoints P) → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ σ m a, e (conjugate ρ σ m) a = σ • e m a)
    (pair : (Fiber7.threePoints P) → (Fiber7.threePoints P) → W)
    (equiv : ∀ (σ : Γ) (a b : (Fiber7.threePoints P)), pair (ρ σ a) (ρ σ b) = σ • pair a b)
    (nd : fiberNondegenerate pair)
    (m : Marking g (Fiber7.threePoints P)) :
    letI := geometricAction ρ g
    ∃ f : Coordinates (Marking g (Fiber7.threePoints P)) L, (∀ σ : Γ, σ • f = f) ∧
      (∀ a : Change g, (∀ i : Change g,
        f.val (reframe (i * a) m) = f.val (reframe i m)) → a = 1) ∧
      (∃! c : Γ → Change g, (∀ σ, reframe (c σ) m = conjugate ρ σ m) ∧
        (∀ (σ : Γ) (i : Change g),
          f.val (reframe (i * c σ) m) = σ • f.val (reframe i m)) ∧
        c 1 = 1 ∧ (∀ σ τ, c (σ * τ) = c τ * c σ) ∧
        (∀ (σ : Γ) (x y : Standard g), frameWeilPullback pair m
          ((c σ).symm x) ((c σ).symm y) = σ • frameWeilPullback pair m x y) ∧
        (∀ σ : Γ, fiberNondegenerate (frameWeilPullback pair (conjugate ρ σ m)) ∧
          ∀ x y : Standard g, frameWeilPullback pair (conjugate ρ σ m) x y =
            σ • frameWeilPullback pair m x y)) ∧
      (∀ (σ : Γ) (a : P), (3 : ℕ) • a = 0 ↔
        ∃ x : Standard g, (conjugate ρ σ m x : P) = a) := by
  exact actualThreeWeil (Fiber7.threePoints P) (fun _ => Iff.rfl) ρ e he action pair equiv nd m

end Q473Plus.Cad.LevelThree

