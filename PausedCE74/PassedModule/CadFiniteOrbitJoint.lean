import CadSumOrbitAway
import CadFiniteCoordinatesPack

namespace Q473Plus.Cad

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W))

open MvPolynomial

set_option maxHeartbeats 1000000 in
theorem exists_separating_frame_away2970 [Infinite K] [FiniteDimensional K L] [IsGalois K L]
    [_root_.Finite (V ≃ₗ[ZMod 3] V)]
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
        (∀ (a : quotientInvariants25 (Ideal.span S) act)
          (f : MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K),
          Ideal.Quotient.mk (Ideal.span S) f = a.val →
          algebraMap K L (y a) = aeval (Sum.elim (u e) v.val) f) ∧
        ∃ P : MvPolynomial (V ≃ₗ[ZMod 3] V) K,
          (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial (V ≃ₗ[ZMod 3] V) K))) ⊆
            regularFreeSpec25 (V ≃ₗ[ZMod 3] V) K ∧
          ∃ d : quotientInvariants25 (Ideal.span S) act,
            d.val = aeval (fun j : V ≃ₗ[ZMod 3] V =>
              Ideal.Quotient.mk (Ideal.span S) (X (Sum.inr j))) P ∧ y d ≠ 0 ∧
            ∃ z : Localization.Away d →ₐ[K] K,
              ∀ a : quotientInvariants25 (Ideal.span S) act,
                z (algebraMap (quotientInvariants25 (Ideal.span S) act) (Localization.Away d) a) = y a ∧
                ∀ f : MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K,
                  Ideal.Quotient.mk (Ideal.span S) f = a.val →
                  algebraMap K L (z (algebraMap (quotientInvariants25 (Ideal.span S) act)
                    (Localization.Away d) a)) = aeval (Sum.elim (u e) v.val) f := by
  obtain ⟨u, inj, point⟩ := exists_separating_frame_coordinates2970 ρ e faithful
  refine ⟨u, inj, ?_⟩
  intro S act equations pull
  obtain ⟨v, free, diag, y, hy, uniq⟩ := point S act equations pull
  have hx : ∀ f ∈ Ideal.span S, aeval (Sum.elim (u e) v.val) f = 0 := by
    have le : Ideal.span S ≤ RingHom.ker
        (aeval (Sum.elim (u e) v.val) :
          MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K →ₐ[K] L).toRingHom :=
      Ideal.span_le.mpr (fun f hf => equations e v f hf)
    exact fun f hf => le hf
  obtain ⟨P, inside, d, hd, nz, z, hz⟩ :=
    sum_orbit_away2970 (Ideal.span S) act pull (u e) v.val v.property hx y hy
  have ynz : y d ≠ 0 := by
    intro he
    apply nz
    rw [← (hz d).2, (hz d).1, he, map_zero]
  refine ⟨v, free, diag, y, ⟨hy, P, inside, d, hd, ynz, z, ?_⟩, ?_⟩
  · intro a
    refine ⟨(hz a).1, ?_⟩
    intro f hf
    rw [(hz a).1]
    exact hy a f hf
  · intro y' hy'
    exact uniq y' hy'.1

end Q473Plus.Cad
