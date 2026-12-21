import CadSameFramePoint25
import Q473Plus.Cad.EtaleFiber

namespace Q473Plus.Cad

theorem galois_frame_point2970
    {K L V W A : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W] [CommRing A] [Algebra K A]
    (e : V ≃ₗ[ZMod 3] W)
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)) (faithful : Function.Injective ρ)
    [IsGalois K L]
    (q : (V ≃ₗ[ZMod 3] W) → {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v} → A →ₐ[K] L)
    (inv : ∀ (x : V ≃ₗ[ZMod 3] W) (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v})
      (h : V ≃ₗ[ZMod 3] V), (∀ j, w.val j = v.val (h * j)) → q (h.trans x) w = q x v)
    (gal : ∀ (σ : L ≃ₐ[K] L) (x : V ≃ₗ[ZMod 3] W)
      (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v}),
      (∀ j, w.val j = σ (v.val j)) → ∀ a, σ (q x v a) = q (x.trans (ρ σ)) w a) :
    ∃ v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v},
      (∀ σ, ∃! h : V ≃ₗ[ZMod 3] V, e.trans (ρ σ) = h.trans e ∧
        ∀ j, σ (v.val j) = v.val (h * j)) ∧
      ∃! y : A →ₐ[K] K, ∀ a, algebraMap K L (y a) = q e v a := by
  exact same_frame_rational25 e ρ faithful
    (fun z fixed => IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed z).mpr fixed)) q inv gal

end Q473Plus.Cad
