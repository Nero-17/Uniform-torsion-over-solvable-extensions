import Q473Plus.Effect.DimensionByIntegrality

namespace Q473Plus.Effect
open scoped TensorProduct

set_option maxHeartbeats 1200000 in
theorem ringKrullDim_tensor_le_of_integral_adjoin {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (k : Type*) [Field k] [Algebra A k] {d : ℕ} (x : Fin d → S)
    (integral : Algebra.IsIntegral (Algebra.adjoin A (Set.range x)) S) :
    ringKrullDim (k ⊗[A] S) ≤ d := by
  let f : S →ₐ[A] k ⊗[A] S := Algebra.TensorProduct.includeRight
  let B := Algebra.adjoin k (Set.range (f ∘ x))
  have maps : ∀ s ∈ Algebra.adjoin A (Set.range x), f s ∈ B := by
    intro s hs
    refine Algebra.adjoin_induction (p := fun s _ => f s ∈ B) ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨i,rfl⟩
      exact Algebra.subset_adjoin (s := Set.range (f ∘ x)) ⟨i,rfl⟩
    · intro a
      rw [f.commutes,IsScalarTower.algebraMap_apply A k (k ⊗[A] S)]
      exact B.algebraMap_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact B.add_mem ha hb
    · intro a b _ _ ha hb
      rw [map_mul]
      exact B.mul_mem ha hb
  let g : Algebra.adjoin A (Set.range x) →+* B :=
    (f.toRingHom.comp (Algebra.adjoin A (Set.range x)).val.toRingHom).codRestrict B
      (fun s => maps s.val s.property)
  apply ringKrullDim_le_of_integral_adjoin (k := k) (f ∘ x)
  constructor
  intro t
  refine TensorProduct.induction_on t isIntegral_zero ?_ (fun _ _ ha hb => ha.add hb)
  intro a s
  have right : IsIntegral B (f s) :=
    IsIntegral.map_of_comp_eq g f.toRingHom rfl (integral.1 s)
  have left : IsIntegral B (algebraMap k (k ⊗[A] S) a) :=
    isIntegral_algebraMap (x := (⟨_, B.algebraMap_mem a⟩ : B))
  have eq : a ⊗ₜ[A] s = algebraMap k (k ⊗[A] S) a * f s := by
    change a ⊗ₜ[A] s = (a ⊗ₜ[A] (1 : S)) * ((1 : k) ⊗ₜ[A] s)
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [eq]
  exact left.mul right
#print axioms ringKrullDim_tensor_le_of_integral_adjoin
end Q473Plus.Effect
