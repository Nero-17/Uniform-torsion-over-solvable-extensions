import CadInvariantEquationsPack

namespace Q473Plus.Cad

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W))

def frameCoordinateIndex2970 (V : Type) [AddCommGroup V] [Module (ZMod 3) V] :=
  Sum {f : (V ≃ₗ[ZMod 3] W) → L //
    ∀ (σ : L ≃ₐ[K] L) x, σ (f x) = f (x.trans (ρ σ))} (V ≃ₗ[ZMod 3] V)

def frameCoordinate2970 (x : V ≃ₗ[ZMod 3] W)
    (v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v}) :
    frameCoordinateIndex2970 ρ V → L :=
  Sum.elim (fun f => f.val x) v.val

def frameShift2970 (h : V ≃ₗ[ZMod 3] V) :
    frameCoordinateIndex2970 ρ V → frameCoordinateIndex2970 ρ V :=
  Sum.map (fun f => ⟨fun x => f.val (h.trans x), fun σ x => f.property σ (h.trans x)⟩)
    (fun j => h * j)

theorem frameCoordinate_move2970 (x : V ≃ₗ[ZMod 3] W)
    (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v})
    (h : V ≃ₗ[ZMod 3] V) (hw : ∀ j, w.val j = v.val (h * j)) :
    ∀ i, frameCoordinate2970 ρ (h.trans x) w i =
      frameCoordinate2970 ρ x v (frameShift2970 ρ h i) := by
  intro i
  cases i with
  | inl f => rfl
  | inr j => exact hw j

theorem frameCoordinate_gal2970 (σ : L ≃ₐ[K] L) (x : V ≃ₗ[ZMod 3] W)
    (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v})
    (hw : ∀ j, w.val j = σ (v.val j)) :
    ∀ i, σ (frameCoordinate2970 ρ x v i) = frameCoordinate2970 ρ (x.trans (ρ σ)) w i := by
  intro i
  cases i with
  | inl f => exact f.property σ x
  | inr j => exact (hw j).symm

open MvPolynomial

theorem frame_coordinate_point2970 [Infinite K] [FiniteDimensional K L] [IsGalois K L]
    (e : V ≃ₗ[ZMod 3] W) (faithful : Function.Injective ρ)
    (S : Set (MvPolynomial (frameCoordinateIndex2970 ρ V) K))
    (act : (V ≃ₗ[ZMod 3] V) →
      (MvPolynomial (frameCoordinateIndex2970 ρ V) K ⧸ Ideal.span S) ≃ₐ[K]
      (MvPolynomial (frameCoordinateIndex2970 ρ V) K ⧸ Ideal.span S))
    (equations : ∀ x v, ∀ f ∈ S, aeval (frameCoordinate2970 ρ x v) f = 0)
    (pull : ∀ h i, act h (Ideal.Quotient.mk (Ideal.span S) (X i)) =
      Ideal.Quotient.mk (Ideal.span S) (X (frameShift2970 ρ h i))) :
    ∃ v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v},
      evalPoint25 K v.val ∈ regularFreeSpec25 (V ≃ₗ[ZMod 3] V) K ∧
      (∀ σ, ∃! h : V ≃ₗ[ZMod 3] V, e.trans (ρ σ) = h.trans e ∧
        ∀ j, σ (v.val j) = v.val (h * j)) ∧
      ∃! y : quotientInvariants25 (Ideal.span S) act →ₐ[K] K,
        ∀ (a : quotientInvariants25 (Ideal.span S) act)
          (f : MvPolynomial (frameCoordinateIndex2970 ρ V) K),
          Ideal.Quotient.mk (Ideal.span S) f = a.val →
          algebraMap K L (y a) = aeval (frameCoordinate2970 ρ e v) f :=
  invariant_equations_point2970 e ρ faithful S act (frameCoordinate2970 ρ)
    equations (frameShift2970 ρ) pull (frameCoordinate_move2970 ρ) (frameCoordinate_gal2970 ρ)

end Q473Plus.Cad
