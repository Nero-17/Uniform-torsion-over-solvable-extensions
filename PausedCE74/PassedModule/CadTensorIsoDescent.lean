import CadTensorFixedRing
import CadAffineFixedIso

open scoped TensorProduct
namespace Q473Plus.Cad

theorem tensor_iso_descent2970 {K L A B : Type*}
    [Field K] [Field L] [Algebra K L] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    (i : A →ₐ[K] (A ⊗[K] L)) (j : B →ₐ[K] (B ⊗[K] L))
    (ia : ∀ a, i a = a ⊗ₜ[K] (1 : L)) (jb : ∀ b, j b = b ⊗ₜ[K] (1 : L))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (s : (L ≃ₐ[K] L) → (A ⊗[K] L) ≃ₐ[K] (A ⊗[K] L))
    (t : (L ≃ₐ[K] L) → (B ⊗[K] L) ≃ₐ[K] (B ⊗[K] L))
    (hs : ∀ σ z, s σ z = TensorProduct.map (LinearMap.id : A →ₗ[K] A) σ.toLinearMap z)
    (ht : ∀ σ z, t σ z = TensorProduct.map (LinearMap.id : B →ₗ[K] B) σ.toLinearMap z)
    (fixedField : ∀ x : L, (∀ σ : L ≃ₐ[K] L, σ x = x) →
      ∃ k : K, algebraMap K L k = x)
    (F : (B ⊗[K] L) ≃ₐ[K] (A ⊗[K] L))
    (gal : ∀ σ d, s σ (F d) = F (t σ d)) :
    ∃! E : B ≃ₐ[K] A, (∀ b, i (E b) = F (j b)) ∧
      (∀ a, j (E.symm a) = F.symm (i a)) := by
  refine affine_fixed_iso2970 i j hi hj s t ?_ ?_ F gal
  · intro c
    simp only [hs, ia]
    exact tensorFixedRing2970 c fixedField
  · intro d
    simp only [ht, jb]
    exact tensorFixedRing2970 d fixedField

end Q473Plus.Cad
