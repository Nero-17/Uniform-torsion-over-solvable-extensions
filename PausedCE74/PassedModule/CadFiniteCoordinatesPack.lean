import CadInvariantEquationsPack

namespace Q473Plus.Cad

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W))

open MvPolynomial

theorem finite_frame_coordinate_point2970 [Infinite K] [FiniteDimensional K L] [IsGalois K L]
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
      Ideal.Quotient.mk (Ideal.span S) (X (Sum.map (fun j => h * j) (fun j => h * j) i))) :
    ∃ v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v},
      evalPoint25 K v.val ∈ regularFreeSpec25 (V ≃ₗ[ZMod 3] V) K ∧
      (∀ σ, ∃! h : V ≃ₗ[ZMod 3] V, e.trans (ρ σ) = h.trans e ∧
        ∀ j, σ (v.val j) = v.val (h * j)) ∧
      ∃! y : quotientInvariants25 (Ideal.span S) act →ₐ[K] K,
        ∀ (a : quotientInvariants25 (Ideal.span S) act)
          (f : MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K),
          Ideal.Quotient.mk (Ideal.span S) f = a.val →
          algebraMap K L (y a) = aeval (Sum.elim (u e) v.val) f :=
  by
    refine invariant_equations_point2970 e ρ faithful S act
      (fun x v => Sum.elim (u x) v.val) equations
      (fun h => Sum.map (fun j => h * j) (fun j => h * j)) pull ?_ ?_
    · intro x v w h hw i
      cases i with
      | inl j => exact move x h j
      | inr j => exact hw j
    · intro σ x v w hw i
      cases i with
      | inl j => exact gal σ x j
      | inr j => exact (hw j).symm

theorem exists_separating_frame_coordinates2970 [Infinite K] [FiniteDimensional K L] [IsGalois K L]
    (e : V ≃ₗ[ZMod 3] W) (faithful : Function.Injective ρ)
    : ∃ u : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L,
      Function.Injective u ∧ ∀
    (S : Set (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K))
    (act : (V ≃ₗ[ZMod 3] V) →
      (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ Ideal.span S) ≃ₐ[K]
      (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ Ideal.span S))
    (equations : ∀ (x : V ≃ₗ[ZMod 3] W) (v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v}),
      ∀ f ∈ S, aeval (Sum.elim (u x) v.val) f = 0)
    (pull : ∀ h i, act h (Ideal.Quotient.mk (Ideal.span S) (X i)) =
      Ideal.Quotient.mk (Ideal.span S) (X (Sum.map (fun j => h * j) (fun j => h * j) i))),
    ∃ v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v},
      evalPoint25 K v.val ∈ regularFreeSpec25 (V ≃ₗ[ZMod 3] V) K ∧
      (∀ σ, ∃! h : V ≃ₗ[ZMod 3] V, e.trans (ρ σ) = h.trans e ∧
        ∀ j, σ (v.val j) = v.val (h * j)) ∧
      ∃! y : quotientInvariants25 (Ideal.span S) act →ₐ[K] K,
        ∀ (a : quotientInvariants25 (Ideal.span S) act)
          (f : MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K),
          Ideal.Quotient.mk (Ideal.span S) f = a.val →
          algebraMap K L (y a) = aeval (Sum.elim (u e) v.val) f := by
  obtain ⟨u, inj, move, gal, _⟩ := all_linear_frames2970 e ρ faithful
  refine ⟨u, inj, ?_⟩
  intro S act equations pull
  exact finite_frame_coordinate_point2970 ρ e faithful u move
    (fun σ x j => (gal σ x j).symm) S act equations pull

end Q473Plus.Cad

