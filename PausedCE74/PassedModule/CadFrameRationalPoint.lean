import CadAllLinearFrames

namespace Q473Plus.Cad

theorem affine_fixed_descent473 {K L A : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A]
    (fixedField : ∀ z : L, (∀ σ : L ≃ₐ[K] L, σ z = z) → ∃ c : K, algebraMap K L c = z)
    (x : A →ₐ[K] L) (fixed : ∀ σ : L ≃ₐ[K] L, ∀ a : A, σ (x a) = x a) :
    ∃! y : A →ₐ[K] K, ∀ a : A, algebraMap K L (y a) = x a := by
  choose f hf using fun a => fixedField (x a) (fun σ => fixed σ a)
  have inj := (algebraMap K L).injective
  let y : A →ₐ[K] K :=
    { toFun := f
      map_zero' := by apply inj; rw [hf, map_zero, map_zero]
      map_one' := by apply inj; rw [hf, map_one, map_one]
      map_add' := by intro a b; apply inj; rw [hf, map_add, map_add, hf, hf]
      map_mul' := by intro a b; apply inj; rw [hf, map_mul, map_mul, hf, hf]
      commutes' := by intro c; apply inj; exact (hf _).trans (x.commutes c) }
  refine ⟨y,hf,?_⟩
  intro z hz
  apply AlgHom.ext
  intro a
  exact inj ((hz a).trans (hf a).symm)

theorem frame_affine_point2970
    {K L V W A : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W] [CommRing A] [Algebra K A]
    (e : V ≃ₗ[ZMod 3] W)
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)) (faithful : Function.Injective ρ)
    (fixedField : ∀ z : L, (∀ σ : L ≃ₐ[K] L, σ z = z) → ∃ c : K, algebraMap K L c = z)
    (chart : ∀ u : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L,
      Function.Injective u →
      (∀ (x : V ≃ₗ[ZMod 3] W) (h j : V ≃ₗ[ZMod 3] V), u (h.trans x) j = u x (h * j)) →
      (∀ σ (x : V ≃ₗ[ZMod 3] W) j, u (x.trans (ρ σ)) j = σ (u x j)) →
      ∃ q : (V ≃ₗ[ZMod 3] W) → (A →ₐ[K] L),
        (∀ (x : V ≃ₗ[ZMod 3] W) (h : V ≃ₗ[ZMod 3] V), q (h.trans x) = q x) ∧
        (∀ (σ : L ≃ₐ[K] L) (x : V ≃ₗ[ZMod 3] W) (a : A), σ (q x a) = q (x.trans (ρ σ)) a)) :
    ∃ q : (V ≃ₗ[ZMod 3] W) → (A →ₐ[K] L),
      ∃! y : A →ₐ[K] K, ∀ a, algebraMap K L (y a) = q e a := by
  obtain ⟨u, inj, act, gal, diag⟩ := all_linear_frames2970 e ρ faithful
  obtain ⟨q, inv, eqv⟩ := chart u inj act gal
  refine ⟨q, affine_fixed_descent473 fixedField (q e) ?_⟩
  intro σ a
  obtain ⟨b,hb,_⟩ := diag σ
  rw [eqv, hb.1, inv]

end Q473Plus.Cad
