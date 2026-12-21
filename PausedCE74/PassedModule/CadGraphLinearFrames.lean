import CadOrbitGraphCollision

namespace Q473Plus.Cad
open MvPolynomial

set_option maxHeartbeats 1200000 in
theorem graph_linear_frames2970
    {K L V W : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W] [_root_.Finite (V ≃ₗ[ZMod 3] V)]
    (e : V ≃ₗ[ZMod 3] W)
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)) (faithful : Function.Injective ρ) :
    ∃ u : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L, Function.Injective u ∧
      (∀ σ (x : V ≃ₗ[ZMod 3] W) j, u (x.trans (ρ σ)) j = σ (u x j)) ∧ ∀
    (I : Ideal (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K))
    (act : (V ≃ₗ[ZMod 3] V) → (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ I) ≃ₐ[K] (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ I))
    (pull : ∀ g i, act g (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mk I (MvPolynomial.X (Sum.map (fun j => g * j) (fun j => g * j) i)))
    (v : (V ≃ₗ[ZMod 3] V) → L) (hx : ∀ f ∈ I, aeval (Sum.elim (u e) v) f = 0)
    (_free : regularFree25 v),
    let y := Ideal.Quotient.liftₐ I (aeval (Sum.elim (u e) v)) hx
    ∃ b : (V ≃ₗ[ZMod 3] V) ≃ {x :
      (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ I) →ₐ[K] L //
      x.comp (quotientInvariants25 I act).val = y.comp (quotientInvariants25 I act).val},
      ∀ g, (∀ r, (b g).val r = y (act g r)) ∧
        (∀ j, (b g).val (Ideal.Quotient.mk I (X (Sum.inl j))) = u (g.trans e) j) ∧
        (∀ j, (b g).val (Ideal.Quotient.mk I (X (Sum.inr j))) = v (g * j)) := by
  obtain ⟨u, inj, move, gal, _⟩ := all_linear_frames2970 e ρ faithful
  refine ⟨u, inj, gal, ?_⟩
  intro I act pull v hx free
  obtain ⟨b, hb⟩ := sum_graph_fiber2970 I act pull (u e) v hx free
  refine ⟨b, fun g => ⟨hb g, ?_, ?_⟩⟩
  · intro j
    rw [hb, pull, move]
    change aeval (Sum.elim (u e) v)
      (X (Sum.inl (g * j)) : MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K) = _
    simp
  · intro j
    rw [hb, pull]
    change aeval (Sum.elim (u e) v)
      (X (Sum.inr (g * j)) : MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K) = _
    simp

end Q473Plus.Cad
