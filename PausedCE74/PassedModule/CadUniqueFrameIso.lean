import CadUniqueCollision

namespace Q473Plus.Cad

-- CE74 2970. Transport the unique collision through the two markings of three-torsion.
set_option maxHeartbeats 1500000 in
theorem unique_frame_iso2970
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
    (ay : ∀ σ t, ρ' σ (y t) = y (ψ σ t)) :
    ∃! g : V ≃ₗ[ZMod 3] V,
      (∀ j, u j = u' (g * j)) ∧ (∀ j, v j = v' (g * j)) ∧
      (∀ σ, ψ σ * g = g * χ σ) ∧
      ∃! F : W ≃ₗ[ZMod 3] W', (∀ t, F (x t) = y (g t)) ∧
        ∀ σ w, F (ρ σ w) = ρ' σ (F w) := by
  obtain ⟨g, ⟨hu,hv',inter⟩, unique⟩ :=
    unique_collision_intertwine2970 I act pull u v u' v' hx hy point read read' free χ ψ hv hw
  refine ⟨g, ⟨hu,hv',inter,?_⟩, fun a ha => unique a ⟨ha.1,ha.2.1,ha.2.2.1⟩⟩
  let F := x.symm.trans (g.trans y)
  have hf (t : V) : F (x t) = y (g t) := by simp [F]
  refine ⟨F, ⟨hf, ?_⟩, ?_⟩
  · intro σ w
    obtain ⟨t,rfl⟩ := x.surjective w
    rw [ax, hf, hf, ay]
    exact congrArg y (DFunLike.congr_fun (inter σ).symm t)
  · intro f h
    apply LinearEquiv.ext
    intro w
    obtain ⟨t,rfl⟩ := x.surjective w
    exact (h.1 t).trans (hf t).symm

end Q473Plus.Cad
