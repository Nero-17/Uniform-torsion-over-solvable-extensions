import IFrameJoin
import FFixedAffine

namespace Q473Plus.Cad

theorem levelThreeAffine473
    {K A L Γ V W B : Type*} [Field K] [Infinite K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Group Γ] [MulAction Γ L]
    [CommRing B] [Algebra K B]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    [Finite V] [Finite W]
    (ρ : Γ →* (W ≃ₗ[ZMod 3] W))
    (e : (V ≃ₗ[ZMod 3] W) → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ (σ : Γ) (n : V ≃ₗ[ZMod 3] W) (a : A),
      e (n.trans (ρ σ)) a = σ • e n a)
    (m : V ≃ₗ[ZMod 3] W)
    (fixed : ∀ z : L, (∀ σ : Γ, σ • z = z) → ∃ a : K, algebraMap K L a = z) :
    letI := framePre473 V W
    letI := framePost473 V ρ
    letI := frameOrbitAction53 (L := L) (frameCommute473 (V := V) ρ)
    ∃ (y : frameOrbit53 (V ≃ₗ[ZMod 3] V) (V ≃ₗ[ZMod 3] W) L)
      (v : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L),
      (∀ σ : Γ, σ • y = y) ∧
      (∀ n, frameOrbitMap53 n (v n) = y) ∧
      (∀ n (g : V ≃ₗ[ZMod 3] V), (∀ i, v n (i * g) = v n i) → g = 1) ∧
      ∀ (chart : frameOrbit53 (V ≃ₗ[ZMod 3] V) (V ≃ₗ[ZMod 3] W) L → (B →ₐ[K] L)),
        (∀ (σ : Γ) b, chart (σ • y) b = σ • chart y b) →
        ∃! p : B →ₐ[K] K, ∀ n b, algebraMap K L (p b) = chart (frameOrbitMap53 n (v n)) b := by
  letI := framePre473 V W
  letI := framePost473 V ρ
  letI := frameOrbitAction53 (L := L) (frameCommute473 (V := V) ρ)
  obtain ⟨y, v, hy, hv, free, _, _⟩ := levelThreeFrame473 ρ e he action m
  refine ⟨y, v, hy, hv, free, ?_⟩
  intro chart h
  have invariant (σ : Γ) (b : B) : chart y b = σ • chart y b := by
    simpa only [hy σ] using h σ b
  obtain ⟨p, hp, unique⟩ := fixedAffinePoint473 fixed
    (fun _ => chart y) (fun σ _ b => invariant σ b) y hy
  refine ⟨p, fun n b => ?_, fun q hq => unique q (fun b => ?_)⟩
  · rw [hv n]
    exact hp b
  · simpa only [hv m] using hq m b

end Q473Plus.Cad
