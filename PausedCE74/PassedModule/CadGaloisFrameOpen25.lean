import CadGaloisFramePoint
import CadFreeOpen25

namespace Q473Plus.Cad

theorem regularFree_iff_spec25 {G K L : Type} [Group G] [Field K] [Field L]
    [Algebra K L] (v : G → L) :
    regularFree25 v ↔ evalPoint25 K v ∈ regularFreeSpec25 G K := by
  rw [evalPoint_mem_regularFreeSpec25]
  constructor
  · intro hf g hg
    by_contra hn
    apply hg
    apply hf g
    intro j
    by_contra he
    exact hn ⟨j, he⟩
  · intro hs g fixed
    by_contra hg
    obtain ⟨j,hj⟩ := hs g hg
    exact hj (fixed j)

theorem galois_frame_open_point25
    {K L V W A : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W] [CommRing A] [Algebra K A]
    (e : V ≃ₗ[ZMod 3] W)
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)) (faithful : Function.Injective ρ)
    [IsGalois K L] [_root_.Finite (V ≃ₗ[ZMod 3] V)]
    (q : (V ≃ₗ[ZMod 3] W) → {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v} → A →ₐ[K] L)
    (inv : ∀ (x : V ≃ₗ[ZMod 3] W) (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v})
      (h : V ≃ₗ[ZMod 3] V), (∀ j, w.val j = v.val (h * j)) → q (h.trans x) w = q x v)
    (gal : ∀ (σ : L ≃ₐ[K] L) (x : V ≃ₗ[ZMod 3] W)
      (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v}),
      (∀ j, w.val j = σ (v.val j)) → ∀ a, σ (q x v a) = q (x.trans (ρ σ)) w a) :
    IsOpen (regularFreeSpec25 (V ≃ₗ[ZMod 3] V) K) ∧
    ∃ v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v},
      evalPoint25 K v.val ∈ regularFreeSpec25 (V ≃ₗ[ZMod 3] V) K ∧
      (∀ σ, ∃! h : V ≃ₗ[ZMod 3] V, e.trans (ρ σ) = h.trans e ∧
        ∀ j, σ (v.val j) = v.val (h * j)) ∧
      ∃! y : A →ₐ[K] K, ∀ a, algebraMap K L (y a) = q e v a := by
  obtain ⟨v,act,desc⟩ := galois_frame_point2970 e ρ faithful q inv gal
  exact ⟨isOpen_regularFreeSpec25, v, (regularFree_iff_spec25 (K := K) v.val).mp v.property,
    act, desc⟩

end Q473Plus.Cad
