import CadFrameKernel25
import CadActualRepImage
import CadGaloisFramePoint

namespace Q473Plus.Cad

theorem actualRep_kernel_point2970
    {K Ω W A : Type} {g : ℕ} [Field K] [Field Ω] [Algebra K Ω]
    [Infinite K] [IsGalois K Ω] [AddCommGroup W] [Module (ZMod 3) W]
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    [CommRing A] [Algebra K A]
    (e : (Fin (2*g) → ZMod 3) ≃ₗ[ZMod 3] W)
    (ρ : (Ω ≃ₐ[K] Ω) →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous ρ) :
    let V := Fin (2*g) → ZMod 3
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      L = IntermediateField.fixedField ρ.ker ∧
      ∃ (r : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L)) (τ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)),
        Function.Surjective r ∧ τ.comp r = ρ ∧ τ.range = ρ.range ∧
        ∃ χ : (L ≃ₐ[K] L) →* (V ≃ₗ[ZMod 3] V), Function.Injective χ ∧
          ∀ b : V ≃ₗ[ZMod 3] V, ∃ ψ : (L ≃ₐ[K] L) →* (V ≃ₗ[ZMod 3] V),
            ψ.range = χ.range.map (MulAut.conj b⁻¹).toMonoidHom ∧
            (∀ σ, (b.trans e).trans (ρ σ) = (ψ (r σ)).trans (b.trans e)) ∧
            ∀ q : (V ≃ₗ[ZMod 3] W) → {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v} → A →ₐ[K] L,
            (∀ (x : V ≃ₗ[ZMod 3] W) (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v})
              (h : V ≃ₗ[ZMod 3] V), (∀ j, w.val j = v.val (h * j)) → q (h.trans x) w = q x v) →
            (∀ (σ : L ≃ₐ[K] L) (x : V ≃ₗ[ZMod 3] W)
              (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v}), (∀ j, w.val j = σ (v.val j)) →
              ∀ a, σ (q x v a) = q (x.trans (τ σ)) w a) →
            ∃ v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v},
              (∀ (σ : L ≃ₐ[K] L) j, σ (v.val j) = v.val (ψ σ * j)) ∧
              ∃! y : A →ₐ[K] K, ∀ a, algebraMap K L (y a) = q (b.trans e) v a := by
  intro V
  obtain ⟨L, fd, hg, hL, _, r, τ, _, sur, _, inj, comp, point, image⟩ :=
    frame_kernel_descent2970 ρ cont
  letI : FiniteDimensional K L := fd
  letI : IsGalois K L := hg
  obtain ⟨χ, hχ, _, _, hb⟩ := actualRep_image_conjugacy2970 e τ inj
  refine ⟨L, fd, hg, hL, r, τ, sur, comp, image, χ, hχ, ?_⟩
  intro b
  obtain ⟨ψ, him, he⟩ := hb b
  refine ⟨ψ, him, ?_, ?_⟩
  · intro σ
    rw [← point σ]
    exact (he (r σ)).2.1
  · intro q inv gal
    obtain ⟨v, hv, hy⟩ := galois_frame_point2970 (b.trans e) τ inj q inv gal
    refine ⟨v, ?_, hy⟩
    intro σ
    obtain ⟨h, ⟨hh, ha⟩, _⟩ := hv σ
    have eq : h = ψ σ := by
      apply LinearEquiv.ext
      intro x
      apply (b.trans e).injective
      exact DFunLike.congr_fun (hh.symm.trans (he σ).2.1) x
    rw [← eq]
    exact ha

end Q473Plus.Cad
