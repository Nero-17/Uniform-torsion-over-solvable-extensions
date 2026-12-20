import Q473TateWeilTransport
import Q473TateFiber5

namespace Q473Plus.Cad.TateFrame

theorem fixedCoordinatesWeilDescent
    {K A L M Γ G V T W : Type*} [Field K] [Infinite K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Finite M] [Group Γ] [Group G]
    [MulAction G M] [MulAction Γ M] [MulAction Γ L] [MulAction Γ W] [One W]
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
    (equiv : ∀ (σ : Γ) (a b : T), pair (ρ σ a) (ρ σ b) = σ • pair a b) (nd : fiberNondegenerate pair) :
    ∃ f : Coordinates M L, (∀ σ : Γ, σ • f = f) ∧
      (∀ g : G, (∀ i : G, f.val ((i * g) • m) = f.val (i • m)) → g = 1) ∧
      (∃! c : Γ → G, (∀ σ, c σ • m = σ • m) ∧
        (∀ (σ : Γ) (i : G), f.val ((i * c σ) • m) = σ • f.val (i • m)) ∧
        c 1 = 1 ∧ (∀ σ τ, c (σ * τ) = c τ * c σ) ∧
        (∀ (σ : Γ) (x y : V), frameWeilPullback pair (mark m)
          ((changeMark (c σ)).symm x) ((changeMark (c σ)).symm y) =
          σ • frameWeilPullback pair (mark m) x y) ∧
        (∀ σ : Γ, fiberNondegenerate (frameWeilPullback pair (mark (σ • m))) ∧
          ∀ x y : V, frameWeilPullback pair (mark (σ • m)) x y =
            σ • frameWeilPullback pair (mark m) x y)) := by
  obtain ⟨f, fixed, regular, c, hc, unique⟩ :=
    fixedCoordinatesWeil e he action commute free trans m mark changeMark ρ left gal pair equiv
  obtain ⟨lift, coord, unit, rev, transport⟩ := hc
  refine ⟨f, fixed, regular, c, ⟨lift, coord, unit, rev, transport, ?_⟩, ?_⟩
  · intro σ
    rw [← lift σ, left (c σ)]
    exact ⟨(fiberNondegenerate_reframe pair (mark m) (changeMark (c σ))).mpr
      ((fiberNondegenerate_iff pair (mark m)).mpr nd), transport σ⟩
  · rintro d ⟨hd, hdcoord, hdunit, hdrev, htransport, _⟩
    exact unique d ⟨hd, hdcoord, hdunit, hdrev, htransport⟩

end Q473Plus.Cad.TateFrame
