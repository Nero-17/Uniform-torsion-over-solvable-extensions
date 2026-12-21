import CadFrameRationalPoint

namespace Q473Plus.Cad

def regularFree25 {G L : Type} [Group G] (v : G → L) : Prop :=
  ∀ h : G, (∀ j, v (h * j) = v j) → h = 1

theorem same_frame_rational25
    {K L V W A : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W] [CommRing A] [Algebra K A]
    (e : V ≃ₗ[ZMod 3] W)
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)) (faithful : Function.Injective ρ)
    (fixedField : ∀ z : L, (∀ σ : L ≃ₐ[K] L, σ z = z) → ∃ c : K, algebraMap K L c = z)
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
  obtain ⟨u, inj, act, eqv, diag⟩ := all_linear_frames2970 e ρ faithful
  have free (x : V ≃ₗ[ZMod 3] W) : regularFree25 (u x) := by
    intro h fixed
    have he : h.trans x = x := inj (funext fun j => (act x h j).trans (fixed j))
    apply LinearEquiv.ext
    intro z
    apply x.injective
    exact DFunLike.congr_fun he z
  let v (x : V ≃ₗ[ZMod 3] W) := (⟨u x, free x⟩ : {w // regularFree25 w})
  refine ⟨v e, diag, affine_fixed_descent473 fixedField (q e (v e)) ?_⟩
  intro σ a
  obtain ⟨h, hh, _⟩ := diag σ
  have hg := gal σ e (v e) (v (e.trans (ρ σ))) (eqv σ e) a
  rw [hh.1] at hg
  exact hg.trans (DFunLike.congr_fun (inv e (v e) (v (h.trans e)) h (act e h)) a)

end Q473Plus.Cad
