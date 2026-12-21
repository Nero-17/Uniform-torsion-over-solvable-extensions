import CadUniqueFrameIso

namespace Q473Plus.Cad

-- CE74 2970. The shared coordinate decoder reads the pairing in each marking.
set_option maxHeartbeats 1500000 in
theorem unique_vector_weil_iso2970
    {K L V W W' : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup W']
    [Module (ZMod 3) V] [Module (ZMod 3) W] [Module (ZMod 3) W']
    [_root_.Finite (V ≃ₗ[ZMod 3] V)]
    (I : Ideal (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K))
    (act : (V ≃ₗ[ZMod 3] V) → (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ I) ≃ₐ[K] (MvPolynomial ((V ≃ₗ[ZMod 3] V) ⊕ (V ≃ₗ[ZMod 3] V)) K ⧸ I))
    (pull : ∀ g i, act g (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mk I (MvPolynomial.X (Sum.map (fun j => g * j) (fun j => g * j) i)))
    (u v u' v' : (V ≃ₗ[ZMod 3] V) → L)
    (hx : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim u v) f = 0)
    (hy : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim u' v') f = 0)
    (point : quotientInvariants25 I act →ₐ[K] K)
    (read : ∀ a, algebraMap K L (point a) =
      quotientInvariantEval25 I act (MvPolynomial.aeval (Sum.elim u v)) hx a)
    (read' : ∀ a, algebraMap K L (point a) =
      quotientInvariantEval25 I act (MvPolynomial.aeval (Sum.elim u' v')) hy a)
    (free : regularFree25 v')
    (χ ψ : (L ≃ₐ[K] L) →* (V ≃ₗ[ZMod 3] V))
    (hv : ∀ (σ : L ≃ₐ[K] L) j, σ (v j) = v (χ σ * j))
    (hw : ∀ (σ : L ≃ₐ[K] L) j, σ (v' j) = v' (ψ σ * j))
    (x : V ≃ₗ[ZMod 3] W) (y : V ≃ₗ[ZMod 3] W')
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W))
    (ρ' : (L ≃ₐ[K] L) →* (W' ≃ₗ[ZMod 3] W'))
    (ax : ∀ σ t, ρ σ (x t) = x (χ σ t))
    (ay : ∀ σ t, ρ' σ (y t) = y (ψ σ t))
    (p : W → W → rootsOfUnity 3 L) (q : W' → W' → rootsOfUnity 3 L)
    (decode : ((V ≃ₗ[ZMod 3] V) → L) → V → V → rootsOfUnity 3 L)
    (left : ∀ a b, decode u a b = p (x a) (x b))
    (right : ∀ (j : V ≃ₗ[ZMod 3] V) a b, decode (fun k => u' (j * k)) a b = q (y (j a)) (y (j b))) :
    ∃! g : V ≃ₗ[ZMod 3] V,
      (∀ j, u j = u' (g * j)) ∧ (∀ j, v j = v' (g * j)) ∧
      (∀ σ, ψ σ * g = g * χ σ) ∧
      ∃! F : W ≃ₗ[ZMod 3] W', (∀ t, F (x t) = y (g t)) ∧
        (∀ σ w, F (ρ σ w) = ρ' σ (F w)) ∧
        ∀ a b, p a b = q (F a) (F b) := by
  obtain ⟨g, ⟨hu, hmove, inter, F, ⟨hf, equiv⟩, uniqueF⟩, uniqueG⟩ :=
    unique_frame_iso2970 I act pull u v u' v' hx hy point read read' free χ ψ hv hw x y ρ ρ' ax ay
  refine ⟨g, ⟨hu, hmove, inter, F, ⟨hf, equiv, ?_⟩, ?_⟩, ?_⟩
  · intro a b
    obtain ⟨i, rfl⟩ := x.surjective a
    obtain ⟨j, rfl⟩ := x.surjective b
    rw [hf, hf, ← left, show u = (fun k => u' (g * k)) from funext hu, right]
  · intro f h
    exact uniqueF f ⟨h.1, h.2.1⟩
  · intro a ha
    have ea : a = g := by
      apply mul_inv_eq_one.mp
      apply free
      intro j
      simpa only [mul_assoc, mul_inv_cancel_left] using
        (ha.2.1 (g⁻¹ * j)).symm.trans (hmove (g⁻¹ * j))
    exact ea

theorem frame_pairing_read2970 {L V W : Type} [Field L]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W]
    (x : V ≃ₗ[ZMod 3] W)
    (u : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → L)
    (inj : Function.Injective u)
    (move : ∀ (z : V ≃ₗ[ZMod 3] W) (h : V ≃ₗ[ZMod 3] V) j, u (h.trans z) j = u z (h * j))
    (p : W → W → rootsOfUnity 3 L) :
    ∃ d : ((V ≃ₗ[ZMod 3] V) → L) → V → V → rootsOfUnity 3 L,
      (∀ a b, d (u x) a b = p (x a) (x b)) ∧
      ∀ (y : V ≃ₗ[ZMod 3] W) (h : V ≃ₗ[ZMod 3] V) a b,
        d (fun j => u y (h * j)) a b = p (y (h a)) (y (h b)) := by
  classical
  letI : Nonempty (V ≃ₗ[ZMod 3] W) := ⟨x⟩
  refine ⟨fun z a b => p ((Function.invFun u z) a) ((Function.invFun u z) b), ?_, ?_⟩
  · intro a b
    exact congrArg (fun z : V ≃ₗ[ZMod 3] W => p (z a) (z b)) (Function.leftInverse_invFun inj x)
  · intro y h a b
    have he : (fun j => u y (h * j)) = u (h.trans y) := (funext (move y h)).symm
    exact congrArg (fun z : V ≃ₗ[ZMod 3] W => p (z a) (z b)) ((congrArg (Function.invFun u) he).trans (Function.leftInverse_invFun inj (h.trans y)))

end Q473Plus.Cad
