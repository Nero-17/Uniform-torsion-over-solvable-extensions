import CadGaloisTensorIso
import CadPolarAffineGlue

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory
namespace Q473Plus.Cad

set_option maxHeartbeats 1500000 in
theorem galois_affine_squares2970 {K L A B : Type}
    [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (F : (B ⊗[K] L) ≃ₐ[K] (A ⊗[K] L))
    (gal : ∀ (σ : L ≃ₐ[K] L) d,
      TensorProduct.map (LinearMap.id : A →ₗ[K] A) σ.toLinearMap (F d) =
        F (TensorProduct.map (LinearMap.id : B →ₗ[K] B) σ.toLinearMap d)) :
    let i : A →ₐ[K] (A ⊗[K] L) := Algebra.TensorProduct.includeLeft
    let j : B →ₐ[K] (B ⊗[K] L) := Algebra.TensorProduct.includeLeft
    ∃! E : B ≃ₐ[K] A,
      (Spec.map (CommRingCat.ofHom i.toRingHom) ≫
        Spec.map (CommRingCat.ofHom E.toAlgHom.toRingHom) =
        Spec.map (CommRingCat.ofHom F.toAlgHom.toRingHom) ≫
          Spec.map (CommRingCat.ofHom j.toRingHom)) ∧
      (Spec.map (CommRingCat.ofHom j.toRingHom) ≫
        Spec.map (CommRingCat.ofHom E.symm.toAlgHom.toRingHom) =
        Spec.map (CommRingCat.ofHom F.symm.toAlgHom.toRingHom) ≫
          Spec.map (CommRingCat.ofHom i.toRingHom)) := by
  intro i j
  obtain ⟨E, ⟨he, hi⟩, unique⟩ := galois_tensor_iso2970 F gal
  refine ⟨E, ⟨?_, ?_⟩, ?_⟩
  · rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext b
    exact he b
  · rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact hi a
  · intro e h
    obtain ⟨f,g⟩ := h
    rw [← Spec.map_comp, ← Spec.map_comp] at f g
    apply unique
    constructor
    · intro b
      exact congrArg (fun m : CommRingCat.of B ⟶ CommRingCat.of (A ⊗[K] L) => m.hom b)
        (Spec.map_injective f)
    · intro a
      exact congrArg (fun m : CommRingCat.of A ⟶ CommRingCat.of (B ⊗[K] L) => m.hom a)
        (Spec.map_injective g)

end Q473Plus.Cad
