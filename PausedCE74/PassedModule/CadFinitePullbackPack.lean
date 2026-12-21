import CadFiniteCoordinatesPack

namespace Q473Plus.Cad

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W))

open MvPolynomial

theorem finite_frame_pullback2970 [Infinite K] [FiniteDimensional K L] [IsGalois K L]
    (e : V ≃ₗ[ZMod 3] W) (faithful : Function.Injective ρ)
    (u : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L)
    (move : ∀ (x : V ≃ₗ[ZMod 3] W) (h : V ≃ₗ[ZMod 3] V) j, u (h.trans x) j = u x (h * j))
    (gal : ∀ (σ : L ≃ₐ[K] L) (x : V ≃ₗ[ZMod 3] W) j, σ (u x j) = u (x.trans (ρ σ)) j)
    (S : Set (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K))
    (act : (V ≃ₗ[ZMod 3] V) →
      (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ Ideal.span S) ≃ₐ[K]
      (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ Ideal.span S))
    (equations : ∀ (x : V ≃ₗ[ZMod 3] W) (v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v}),
      ∀ f ∈ S, aeval (Sum.elim (u x) v.val) f = 0)
    (pull : ∀ h i, act h (Ideal.Quotient.mk (Ideal.span S) (X i)) =
      Ideal.Quotient.mk (Ideal.span S) (X (Sum.map (fun j => h * j) (fun j => h * j) i)))
    {B : Type} [CommRing B] [Algebra K B]
    (pullback : B →ₐ[K] quotientInvariants25 (Ideal.span S) act) :
    ∃ v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v},
      evalPoint25 K v.val ∈ regularFreeSpec25 (V ≃ₗ[ZMod 3] V) K ∧
      (∀ σ, ∃! h : V ≃ₗ[ZMod 3] V, e.trans (ρ σ) = h.trans e ∧
        ∀ j, σ (v.val j) = v.val (h * j)) ∧
      ∃! z : B →ₐ[K] K, ∀ (b : B)
        (f : MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K),
        Ideal.Quotient.mk (Ideal.span S) f = (pullback b).val →
        algebraMap K L (z b) = aeval (Sum.elim (u e) v.val) f := by
  obtain ⟨v, hopen, hdiag, y, hy, _⟩ :=
    finite_frame_coordinate_point2970 ρ e faithful u move gal S act equations pull
  refine ⟨v, hopen, hdiag, y.comp pullback, ?_, ?_⟩
  · intro b f hf
    exact hy (pullback b) f hf
  · intro z hz
    apply AlgHom.ext
    intro b
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (pullback b).val
    apply (algebraMap K L).injective
    exact (hz b f hf).trans (hy (pullback b) f hf).symm

end Q473Plus.Cad
