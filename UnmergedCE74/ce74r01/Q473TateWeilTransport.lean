import Q473TateFrameCoordinates
import Q473Tate5

namespace Q473Plus.Cad.TateFrame

theorem fixedCoordinatesWeil
    {K A L M Γ G V T W : Type*} [Field K] [Infinite K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Finite M] [Group Γ] [Group G]
    [MulAction G M] [MulAction Γ M] [MulAction Γ L] [MulAction Γ W]
    [AddCommGroup V] [Module (ZMod 3) V] [AddCommGroup T] [Module (ZMod 3) T]
    (e : M → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ (σ : Γ) (n : M) (a : A), e (σ • n) a = σ • e n a)
    (commute : ∀ (σ : Γ) (g : G) (n : M), σ • (g • n) = g • (σ • n))
    (free : ∀ (n : M) (g : G), g • n = n → g = 1)
    (trans : ∀ n t : M, ∃ g : G, g • n = t)
    (m : M) (mark : M → (V ≃ₗ[ZMod 3] T))
    (changeMark : G →* (V ≃ₗ[ZMod 3] V)) (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (left : ∀ g : G, mark (g • m) = (changeMark g).symm.trans (mark m))
    (gal : ∀ σ : Γ, mark (σ • m) = (mark m).trans (ρ σ))
    (pair : T → T → W)
    (equiv : ∀ (σ : Γ) (a b : T), pair (ρ σ a) (ρ σ b) = σ • pair a b) :
    ∃ f : Coordinates M L, (∀ σ : Γ, σ • f = f) ∧
      (∀ g : G, (∀ i : G, f.val ((i * g) • m) = f.val (i • m)) → g = 1) ∧
      (∃! c : Γ → G, (∀ σ, c σ • m = σ • m) ∧
        (∀ (σ : Γ) (i : G), f.val ((i * c σ) • m) = σ • f.val (i • m)) ∧
        c 1 = 1 ∧ (∀ σ τ, c (σ * τ) = c τ * c σ) ∧
        (∀ (σ : Γ) (x y : V), frameWeilPullback pair (mark m)
          ((changeMark (c σ)).symm x) ((changeMark (c σ)).symm y) =
          σ • frameWeilPullback pair (mark m) x y)) := by
  obtain ⟨f, fixed, regular, c, hc, unique⟩ :=
    fixedCoordinates e he action commute free trans m
  obtain ⟨lift, coord, unit, rev⟩ := hc
  refine ⟨f, fixed, regular, c, ⟨lift, coord, unit, rev, ?_⟩, ?_⟩
  · apply frameWeilLiftCompatible pair ρ equiv (mark m) (fun σ => changeMark (c σ))
    intro σ
    exact (left (c σ)).symm.trans ((congrArg mark (lift σ)).trans (gal σ))
  · rintro d ⟨hd, hdcoord, hdunit, hdrev, _⟩
    exact unique d ⟨hd, hdcoord, hdunit, hdrev⟩

end Q473Plus.Cad.TateFrame
