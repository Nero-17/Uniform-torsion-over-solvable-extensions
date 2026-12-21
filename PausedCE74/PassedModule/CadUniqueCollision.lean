import CadInvariantCollision
import CadGaloisFramePoint

namespace Q473Plus.Cad

-- CE74 2970: the free second block recovers the same change of marking on both blocks.
theorem unique_collision_intertwine2970
    {K L G : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [Group G] [_root_.Finite G]
    (I : Ideal (MvPolynomial (G ⊕ G) K))
    (act : G → (MvPolynomial (G ⊕ G) K ⧸ I) ≃ₐ[K] (MvPolynomial (G ⊕ G) K ⧸ I))
    (pull : ∀ g i, act g (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mk I (MvPolynomial.X (Sum.map (fun j => g * j) (fun j => g * j) i)))
    (u v u' v' : G → L)
    (hx : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim u v) f = 0)
    (hy : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim u' v') f = 0)
    (point : quotientInvariants25 I act →ₐ[K] K)
    (read : ∀ a, algebraMap K L (point a) =
      quotientInvariantEval25 I act (MvPolynomial.aeval (Sum.elim u v)) hx a)
    (read' : ∀ a, algebraMap K L (point a) =
      quotientInvariantEval25 I act (MvPolynomial.aeval (Sum.elim u' v')) hy a)
    (free : regularFree25 v')
    (χ ψ : (L ≃ₐ[K] L) →* G)
    (hv : ∀ (σ : L ≃ₐ[K] L) j, σ (v j) = v (χ σ * j))
    (hw : ∀ (σ : L ≃ₐ[K] L) j, σ (v' j) = v' (ψ σ * j)) :
    ∃! g : G, (∀ j, u j = u' (g * j)) ∧ (∀ j, v j = v' (g * j)) ∧
      ∀ σ, ψ σ * g = g * χ σ := by
  obtain ⟨g, hu, h⟩ := invariant_collision_coordinates2970 I act pull u v u' v' hx hy point read read'
  have cancel (a b : G) (eq : ∀ j, v' (a * j) = v' (b * j)) : a = b := by
    apply mul_inv_eq_one.mp
    apply free
    intro j
    simpa only [mul_assoc, mul_inv_cancel_left] using eq (b⁻¹ * j)
  refine ⟨g, ⟨hu, h, ?_⟩, ?_⟩
  · intro σ
    apply cancel
    intro j
    rw [mul_assoc, mul_assoc, ← hw, ← h, hv, h]
  · intro a ha
    exact cancel a g (fun j => (ha.2.1 j).symm.trans (h j))

end Q473Plus.Cad
