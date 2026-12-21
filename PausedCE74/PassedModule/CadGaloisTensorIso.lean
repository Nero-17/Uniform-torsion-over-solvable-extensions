import CadTensorBaseInjection
import CadGaloisFramePoint

open scoped TensorProduct
namespace Q473Plus.Cad

theorem galois_tensor_iso2970 {K L A B : Type}
    [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (F : (B ⊗[K] L) ≃ₐ[K] (A ⊗[K] L))
    (gal : ∀ (σ : L ≃ₐ[K] L) d,
      TensorProduct.map (LinearMap.id : A →ₗ[K] A) σ.toLinearMap (F d) =
        F (TensorProduct.map (LinearMap.id : B →ₗ[K] B) σ.toLinearMap d)) :
    ∃! E : B ≃ₐ[K] A,
      (∀ b, E b ⊗ₜ[K] (1 : L) = F (b ⊗ₜ[K] (1 : L))) ∧
      (∀ a, E.symm a ⊗ₜ[K] (1 : L) = F.symm (a ⊗ₜ[K] (1 : L))) := by
  let i : A →ₐ[K] (A ⊗[K] L) := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[K] (B ⊗[K] L) := Algebra.TensorProduct.includeLeft
  have hi : Function.Injective i := tensor_base_injective2970 (K := K) (L := L) (A := A)
  have hj : Function.Injective j := tensor_base_injective2970 (K := K) (L := L) (A := B)
  have fixedField (z : L) (fixed : ∀ σ : L ≃ₐ[K] L, σ z = z) :
      ∃ k : K, algebraMap K L k = z :=
    IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed z).mpr fixed)
  have forward (b : B) : ∃ a, i a = F (j b) := by
    apply (tensorFixedRing2970 (F (j b)) fixedField).mp
    intro σ
    rw [gal]
    change F (TensorProduct.map (LinearMap.id : B →ₗ[K] B) σ.toLinearMap
      (b ⊗ₜ[K] (1 : L))) = F (b ⊗ₜ[K] (1 : L))
    simp
  choose f hf using forward
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      apply hj
      apply F.injective
      rw [← hf, ← hf, h]
    · intro a
      have pre : ∃ b, j b = F.symm (i a) := by
        apply (tensorFixedRing2970 (F.symm (i a)) fixedField).mp
        intro σ
        apply F.injective
        rw [← gal, F.apply_symm_apply]
        change TensorProduct.map (LinearMap.id : A →ₗ[K] A) σ.toLinearMap
          (a ⊗ₜ[K] (1 : L)) = a ⊗ₜ[K] (1 : L)
        simp
      obtain ⟨b, hb⟩ := pre
      exact ⟨b, hi ((hf b).trans ((congrArg F hb).trans (F.apply_symm_apply _)))⟩
  let E : B ≃ₐ[K] A :=
    { Equiv.ofBijective f bij with
      map_mul' := by
        intro x y
        apply hi
        change i (f (x * y)) = i (f x * f y)
        simp only [hf, map_mul]
      map_add' := by
        intro x y
        apply hi
        change i (f (x + y)) = i (f x + f y)
        simp only [hf, map_add]
      commutes' := by
        intro r
        apply hi
        change i (f (algebraMap K B r)) = i (algebraMap K A r)
        rw [hf, j.commutes, F.commutes, i.commutes] }
  have readback (b : B) : i (E b) = F (j b) := hf b
  refine ⟨E, ⟨readback, ?_⟩, ?_⟩
  · intro a
    change j (E.symm a) = F.symm (i a)
    apply F.injective
    rw [← readback, E.apply_symm_apply, F.apply_symm_apply]
  · intro e he
    exact AlgEquiv.ext fun b => hi ((he.1 b).trans (readback b).symm)

theorem galois_tensor_recover2970 {K L A B : Type}
    [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (F : (B ⊗[K] L) ≃ₐ[K] (A ⊗[K] L))
    (gal : ∀ (σ : L ≃ₐ[K] L) d,
      TensorProduct.map (LinearMap.id : A →ₗ[K] A) σ.toLinearMap (F d) =
        F (TensorProduct.map (LinearMap.id : B →ₗ[K] B) σ.toLinearMap d))
    (scalar : ∀ x : L, F ((1 : B) ⊗ₜ[K] x) = (1 : A) ⊗ₜ[K] x) :
    ∃! E : B ≃ₐ[K] A, ∀ z,
      Algebra.TensorProduct.map E.toAlgHom (AlgHom.id K L) z = F z := by
  obtain ⟨E, ⟨forward, _⟩, _⟩ := galois_tensor_iso2970 F gal
  refine ⟨E, ?_, ?_⟩
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b x =>
      have prod : b ⊗ₜ[K] x =
          (b ⊗ₜ[K] (1 : L)) * ((1 : B) ⊗ₜ[K] x) := by simp
      conv_rhs => rw [prod, map_mul, scalar, ← forward]
      simp
  · intro e he
    apply AlgEquiv.ext
    intro b
    apply tensor_base_injective2970 (K := K) (L := L) (A := A)
    simpa using (he (b ⊗ₜ[K] (1 : L))).trans (forward b).symm

end Q473Plus.Cad
