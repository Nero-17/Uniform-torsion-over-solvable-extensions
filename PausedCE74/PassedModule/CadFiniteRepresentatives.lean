import CadFiniteGeneratedPack

namespace Q473Plus.Cad

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W))

open MvPolynomial

theorem finite_frame_representatives2970 [Infinite K] [FiniteDimensional K L] [IsGalois K L]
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
    {ι : Type} [Finite ι]
    (coord : ι → quotientInvariants25 (Ideal.span S) act) :
    ∃ v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v},
      evalPoint25 K v.val ∈ regularFreeSpec25 (V ≃ₗ[ZMod 3] V) K ∧
      (∀ σ, ∃! h : V ≃ₗ[ZMod 3] V, e.trans (ρ σ) = h.trans e ∧
        ∀ j, σ (v.val j) = v.val (h * j)) ∧
      ∃ y : quotientInvariants25 (Ideal.span S) act →ₐ[K] K,
        (∀ a : quotientInvariants25 (Ideal.span S) act, ∀ f,
          Ideal.Quotient.mk (Ideal.span S) f = a.val →
          algebraMap K L (y a) = aeval (Sum.elim (u e) v.val) f) ∧
        ∃ z : (Algebra.adjoin K (Set.range coord)) →ₐ[K] K,
          z = y.comp (Algebra.adjoin K (Set.range coord)).val ∧
          ∀ (b : Algebra.adjoin K (Set.range coord)),
            (∃ f, Ideal.Quotient.mk (Ideal.span S) f = b.val.val) ∧
            ∀ f g, Ideal.Quotient.mk (Ideal.span S) f = b.val.val →
              Ideal.Quotient.mk (Ideal.span S) g = b.val.val →
              aeval (Sum.elim (u e) v.val) f = algebraMap K L (z b) ∧
              aeval (Sum.elim (u e) v.val) f = aeval (Sum.elim (u e) v.val) g := by
  obtain ⟨v, hopen, hdiag, y, hy, z, ⟨hz, evalz⟩, _⟩ :=
    finite_frame_generated_same_point2970 ρ e faithful u move gal S act equations pull coord
  refine ⟨v, hopen, hdiag, y, hy, z, hz, ?_⟩
  intro b
  refine ⟨Ideal.Quotient.mk_surjective b.val.val, ?_⟩
  intro f g hf hg
  exact ⟨(evalz b f hf).symm, (evalz b f hf).symm.trans (evalz b g hg)⟩

end Q473Plus.Cad
