import CadAvoid
import CadOrbitFrame

namespace Q473Plus.Cad

/-- The orbit of the chosen vector is free. Galois acts on its label by the
same homomorphism as on the marking. No surjectivity onto the frame group is needed. -/
theorem regular_free_marking2970
    {K L G X : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [Group G]
    (χ : (L ≃ₐ[K] L) →* G) (inj : Function.Injective χ)
    (frame : G ≃ X) (gal : (L ≃ₐ[K] L) → X → X)
    (transport : ∀ σ g, gal σ (frame g) = frame (χ σ * g)) :
    ∃ u : X → G → L, Function.Injective u ∧
      (∀ g h j, u (frame (g * h)) j = u (frame g) (h * j)) ∧
      (∀ σ x j, u (gal σ x) j = σ (u x j)) ∧
      (∀ σ, ∃! a : G, gal σ (frame 1) = frame a ∧
        ∀ j, σ (u (frame 1) j) = u (frame 1) (a * j)) := by
  obtain ⟨α,hα,free⟩ := exists_free_nonzero2970 (K := K) (L := L)
  refine ⟨fun x => orbitFrame χ α (frame.symm x),
    (orbitFrame_injective χ inj α hα free).comp frame.symm.injective,?_,?_,?_⟩
  · intro g h j
    simp only [frame.symm_apply_apply, orbitFrame, mul_assoc]
  · intro σ x j
    obtain ⟨g,rfl⟩ := frame.surjective x
    simp only [transport, frame.symm_apply_apply]
    exact orbitFrame_equivariant χ inj α σ g j
  · intro σ
    refine ⟨χ σ, ⟨by rw [transport, mul_one], ?_⟩, ?_⟩
    · intro j
      simp only [frame.symm_apply_apply, orbitFrame, one_mul]
      exact (orbitCoordinate_equivariant χ inj α σ j).symm
    · intro a ha
      apply frame.injective
      rw [← ha.1, transport, mul_one]

end Q473Plus.Cad

