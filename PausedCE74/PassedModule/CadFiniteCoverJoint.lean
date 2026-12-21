import CadFiniteOrbitJoint
import CadOrbitCoverPoint25

namespace Q473Plus.Cad

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W))

open MvPolynomial

set_option maxHeartbeats 2000000 in
theorem exists_separating_frame_cover2970 [Infinite K] [FiniteDimensional K L] [IsGalois K L]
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
              ∀ a : quotientInvariants25 (Ideal.span S) act,
                z (algebraMap (quotientInvariants25 (Ideal.span S) act) (Localization.Away d) a) = y a ∧
                ∀ f : MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K,
                  Ideal.Quotient.mk (Ideal.span S) f = a.val →
                  algebraMap K L (z (algebraMap (quotientInvariants25 (Ideal.span S) act)
                    (Localization.Away d) a)) = aeval (Sum.elim (u e) v.val) f := by
  obtain ⟨cover, chooseP⟩ := regularFree_cover_point25 (V ≃ₗ[ZMod 3] V) K
  obtain ⟨u, inj, point⟩ := exists_separating_frame_away2970 ρ e faithful
  refine ⟨cover, u, inj, ?_⟩
  intro S act equations pull
  obtain ⟨v, free, diag, y, ⟨hy, _⟩, uniq⟩ := point S act equations pull
  have hx : ∀ f ∈ Ideal.span S, aeval (Sum.elim (u e) v.val) f = 0 := by
    have le : Ideal.span S ≤ RingHom.ker
        (aeval (Sum.elim (u e) v.val) :
          MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K →ₐ[K] L).toRingHom :=
      Ideal.span_le.mpr (fun f hf => equations e v f hf)
    exact fun f hf => le hf
  let φ : MvPolynomial (V ≃ₗ[ZMod 3] V) K →ₐ[K]
      (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ Ideal.span S) :=
    aeval (fun j => Ideal.Quotient.mk (Ideal.span S) (X (Sum.inr j)))
  let ev := Ideal.Quotient.liftₐ (Ideal.span S)
    (aeval (Sum.elim (u e) v.val)) hx
  have he : ∀ j, ev (φ (X j)) = v.val j := by
    intro j
    unfold φ
    rw [aeval_X]
    change aeval (Sum.elim (u e) v.val)
      (X (Sum.inr j) : MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K) = v.val j
    simp
  have ha : ∀ g j, act g (φ (X j)) = φ (X (g * j)) := by
    intro g j
    unfold φ
    rw [aeval_X, aeval_X]
    exact pull g (Sum.inr j)
  obtain ⟨P, hp, inside, fixed, nonzero⟩ :=
    chooseP v.val v.property φ ev act he ha
  let d : quotientInvariants25 (Ideal.span S) act := ⟨φ P, fixed⟩
  have readback : ∀ a : quotientInvariants25 (Ideal.span S) act,
      algebraMap K L (y a) = quotientInvariantEval25 (Ideal.span S) act
        (aeval (Sum.elim (u e) v.val)) hx a := by
    intro a
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective a.val
    change algebraMap K L (y a) = ev a.val
    rw [← hf]
    exact hy a f hf
  have nz : quotientInvariantEval25 (Ideal.span S) act
      (aeval (Sum.elim (u e) v.val)) hx d ≠ 0 := nonzero
  obtain ⟨z, hz⟩ := invariant_away_descent2970 (Ideal.span S) act
    (aeval (Sum.elim (u e) v.val)) hx y readback d nz
  have ynz : y d ≠ 0 := by
    intro he
    apply nz
    rw [← (hz d).2, (hz d).1, he, map_zero]
  refine ⟨v, free, diag, y, ⟨hy, P, hp, inside, d, rfl, ynz, z, ?_⟩, ?_⟩
  · intro a
    refine ⟨(hz a).1, ?_⟩
    intro f hf
    rw [(hz a).1]
    exact hy a f hf
  · intro y' hy'
    obtain ⟨P', _, sub', d', hd', hn', z', hz'⟩ := hy'.2
    exact uniq y' ⟨hy'.1, P', sub', d', hd', hn', z', hz'⟩

end Q473Plus.Cad
