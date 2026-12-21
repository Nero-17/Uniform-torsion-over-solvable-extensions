import Q473Plus.GeometricMarkings

open scoped TensorProduct
namespace Q473Plus.Cad

variable {K L A ι : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A]

noncomputable def tensorCoord2970 (b : Module.Basis ι K A) (i : ι) :
    A ⊗[K] L →ₗ[K] L :=
  (TensorProduct.lid K L).toLinearMap.comp
    (TensorProduct.map (b.coord i) (LinearMap.id : L →ₗ[K] L))

@[simp] theorem tensorCoord_tmul2970
    (b : Module.Basis ι K A) (i : ι) (a : A) (x : L) :
    tensorCoord2970 b i (a ⊗ₜ[K] x) = b.repr a i • x := by
  simp [tensorCoord2970, Module.Basis.coord_apply]

theorem tensorCoord_action2970 (b : Module.Basis ι K A) (i : ι)
    (σ : L ≃ₐ[K] L) (z : A ⊗[K] L) :
    tensorCoord2970 b i
      (TensorProduct.map (LinearMap.id : A →ₗ[K] A) σ.toLinearMap z) =
      σ (tensorCoord2970 b i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [map_smul]
  | add x y hx hy => simp [hx, hy]

theorem tensorExpansion2970 (b : Module.Basis ι K A) (z : A ⊗[K] L) :
    ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
      ∑ i ∈ t, b i ⊗ₜ[K] tensorCoord2970 b i z = z := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun t _ => by simp⟩
  | tmul a x =>
      refine ⟨(b.repr a).support, ?_⟩
      intro t ht
      have h : ∑ i ∈ t, b.repr a i • b i = a := by
        have hs : ∑ i ∈ (b.repr a).support, b.repr a i • b i = a := by
          simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr a
        refine (Finset.sum_subset ht ?_).symm.trans hs
        intro i _ hi
        have hz : b.repr a i = 0 := by simpa [Finsupp.mem_support_iff] using hi
        rw [hz, zero_smul]
      calc
        _ = ∑ i ∈ t, (b.repr a i • b i) ⊗ₜ[K] x := by
          apply Finset.sum_congr rfl
          intro i _
          rw [tensorCoord_tmul2970, TensorProduct.smul_tmul]
        _ = a ⊗ₜ[K] x := by rw [← TensorProduct.sum_tmul, h]
  | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨u, hu⟩ := hy
      refine ⟨s ∪ u, ?_⟩
      intro t ht
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [hs t (Finset.Subset.trans Finset.subset_union_left ht),
          hu t (Finset.Subset.trans Finset.subset_union_right ht)]

theorem tensorFixedRing2970 (z : A ⊗[K] L)
    (fixedField : ∀ x : L, (∀ σ : L ≃ₐ[K] L, σ x = x) →
      ∃ k : K, algebraMap K L k = x) :
    (∀ σ : L ≃ₐ[K] L, TensorProduct.map (LinearMap.id : A →ₗ[K] A)
      σ.toLinearMap z = z) ↔ ∃ a : A, a ⊗ₜ[K] (1 : L) = z := by
  classical
  constructor
  · intro fixed
    let b := Module.Free.chooseBasis K A
    obtain ⟨s, hs⟩ := tensorExpansion2970 b z
    have lift (i) : ∃ k : K, algebraMap K L k = tensorCoord2970 b i z := by
      apply fixedField
      intro σ
      rw [← tensorCoord_action2970, fixed]
    choose c hc using lift
    refine ⟨∑ i ∈ s, c i • b i, ?_⟩
    rw [TensorProduct.sum_tmul]
    refine Eq.trans ?_ (hs s (Finset.Subset.refl s))
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hc]
  · rintro ⟨a, rfl⟩ σ
    simp

end Q473Plus.Cad
