import Mathlib

open Matrix

theorem symplectic_realize_778 {R : Type*} [CommRing R]
    (e : ((Fin 2 ⊕ Fin 2) → R) ≃ₗ[R] ((Fin 2 ⊕ Fin 2) → R))
    (h : ∀ x y, e x ⬝ᵥ (J (Fin 2) R *ᵥ e y) = x ⬝ᵥ (J (Fin 2) R *ᵥ y)) :
    ∃ g : symplecticGroup (Fin 2) R, ∀ x, g.val *ᵥ x = e x := by
  let M := LinearMap.toMatrix' e.toLinearMap
  have hm (x) : M *ᵥ x = e x := LinearMap.toMatrix'_mulVec e.toLinearMap x
  have hp (x y : (Fin 2 ⊕ Fin 2) → R) :
      x ⬝ᵥ ((Mᵀ * J (Fin 2) R * M) *ᵥ y) = x ⬝ᵥ (J (Fin 2) R *ᵥ y) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      hm, hm]
    exact h x y
  have hs : M ∈ symplecticGroup (Fin 2) R := by
    apply SymplecticGroup.mem_iff'.mpr
    ext i j
    have hij := hp (Pi.single i 1) (Pi.single j 1)
    rw [single_dotProduct, single_dotProduct, one_mul, one_mul,
      mulVec_single_one, mulVec_single_one] at hij
    exact hij
  exact ⟨⟨M, hs⟩, hm⟩
