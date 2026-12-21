import CadFiniteCoverJoint
import CadAwayOverlap

namespace Q473Plus.Cad

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W))

open MvPolynomial

def compatible_frame_branches2970 {A : Type*} [CommRing A] [Algebra K A]
    (d : A) (y : A →ₐ[K] K) (zd : Localization.Away d →ₐ[K] K) : Prop :=
  ∀ (e : A) (ze : Localization.Away e →ₐ[K] K),
    (∀ a, ze (algebraMap A (Localization.Away e) a) = y a) →
    ∃ (i : Localization.Away d →+* Localization.Away (d * e))
      (j : Localization.Away e →+* Localization.Away (d * e)),
      (∀ a, i (algebraMap A (Localization.Away d) a) =
        algebraMap A (Localization.Away (d * e)) a) ∧
      (∀ a, j (algebraMap A (Localization.Away e) a) =
        algebraMap A (Localization.Away (d * e)) a) ∧
      ∃! z : Localization.Away (d * e) →+* K,
        z.comp i = zd.toRingHom ∧ z.comp j = ze.toRingHom

set_option maxHeartbeats 1500000 in
theorem exists_separating_frame_overlap2970 [Infinite K] [FiniteDimensional K L] [IsGalois K L]
    [_root_.Finite (V ≃ₗ[ZMod 3] V)]
    (e : V ≃ₗ[ZMod 3] W) (faithful : Function.Injective ρ)
    : ∃ cover : Finset (MvPolynomial (V ≃ₗ[ZMod 3] V) K), ∃ u : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L,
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
        ∃ P ∈ cover,
          (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial (V ≃ₗ[ZMod 3] V) K))) ⊆
            regularFreeSpec25 (V ≃ₗ[ZMod 3] V) K ∧
          ∃ d : quotientInvariants25 (Ideal.span S) act,
            d.val = aeval (fun j : V ≃ₗ[ZMod 3] V =>
              Ideal.Quotient.mk (Ideal.span S) (X (Sum.inr j))) P ∧ y d ≠ 0 ∧
            ∃ z : Localization.Away d →ₐ[K] K,
              (∀ a : quotientInvariants25 (Ideal.span S) act,
                z (algebraMap (quotientInvariants25 (Ideal.span S) act) (Localization.Away d) a) = y a ∧
                ∀ f : MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K,
                  Ideal.Quotient.mk (Ideal.span S) f = a.val →
                  algebraMap K L (z (algebraMap (quotientInvariants25 (Ideal.span S) act)
                    (Localization.Away d) a)) = aeval (Sum.elim (u e) v.val) f ) ∧
              compatible_frame_branches2970 d y z := by
  obtain ⟨cover, u, inj, point⟩ := exists_separating_frame_cover2970 ρ e faithful
  refine ⟨cover, u, inj, ?_⟩
  intro S act equations pull
  obtain ⟨v, free, diag, y, ⟨hy, P, hp, sub, d, hd, nz, z, hz⟩, uniq⟩ :=
    point S act equations pull
  refine ⟨v, free, diag, y, ⟨hy, P, hp, sub, d, hd, nz, z, hz, ?_⟩, ?_⟩
  · intro b w hw
    exact away_overlap2970 d b y.toRingHom z.toRingHom w.toRingHom
      (fun a => (hz a).1) hw
  · intro y' hy'
    obtain ⟨h, Q, hQ, hsub, b, hb, hn, w, hw, _⟩ := hy'
    exact uniq y' ⟨h, Q, hQ, hsub, b, hb, hn, w, hw⟩

end Q473Plus.Cad
