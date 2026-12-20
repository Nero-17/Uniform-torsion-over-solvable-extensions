import IFrameLinear
import IFrameOrbit

namespace Q473Plus.Cad

/-- The level-three marking orbit, with the unique change of frame for
each Galois element and the product law of the original descent datum. -/
theorem levelThreeFrame473
    {K A L Γ V W : Type*} [Field K] [Infinite K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Group Γ] [MulAction Γ L]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    [Finite V] [Finite W]
    (ρ : Γ →* (W ≃ₗ[ZMod 3] W))
    (e : (V ≃ₗ[ZMod 3] W) → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ (σ : Γ) (n : V ≃ₗ[ZMod 3] W) (a : A),
      e (n.trans (ρ σ)) a = σ • e n a)
    (m : V ≃ₗ[ZMod 3] W) :
    letI := framePre473 V W
    letI := framePost473 V ρ
    letI := frameOrbitAction53 (L := L) (frameCommute473 (V := V) ρ)
    ∃ (y : frameOrbit53 (V ≃ₗ[ZMod 3] V) (V ≃ₗ[ZMod 3] W) L)
      (v : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L),
      (∀ σ : Γ, σ • y = y) ∧
      (∀ n, frameOrbitMap53 n (v n) = y) ∧
      (∀ n (g : V ≃ₗ[ZMod 3] V), (∀ i, v n (i * g) = v n i) → g = 1) ∧
      (∀ (σ : Γ) (n : V ≃ₗ[ZMod 3] W) i, v (n.trans (ρ σ)) i = σ • v n i) ∧
      (∃! c : Γ → (V ≃ₗ[ZMod 3] V),
        (∀ σ, (c σ).symm.trans m = m.trans (ρ σ)) ∧
        (∀ σ i, v m (i * c σ) = σ • v m i) ∧
        c 1 = 1 ∧ (∀ σ τ, c (σ * τ) = c τ * c σ)) := by
  letI := framePre473 V W
  letI := framePost473 V ρ
  letI := frameFinite473 V W
  have commute := frameCommute473 (V := V) ρ
  letI := frameOrbitAction53 (L := L) commute
  obtain ⟨y, v, point, regular, equiv, _, descent⟩ :=
    finiteFrame53 e he action commute (frameFree473 (V := V) (W := W))
      (frameTrans473 (V := V) (W := W))
      (frameOrbitMap53 (G := V ≃ₗ[ZMod 3] V) (L := L))
      (frameOrbitDiag53 (G := V ≃ₗ[ZMod 3] V) (M := V ≃ₗ[ZMod 3] W) (L := L))
      (frameOrbitField53 (L := L) commute) m
  exact ⟨y.val, v, y.property, point, regular, equiv, descent⟩

end Q473Plus.Cad
