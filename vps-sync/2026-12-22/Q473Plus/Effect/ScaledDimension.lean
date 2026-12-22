import Q473Plus.Effect.DimensionByIntegrality

namespace Q473Plus.Effect
open scoped TensorProduct

set_option maxHeartbeats 1200000 in
theorem ringKrullDim_tensor_le_of_scaled_generators {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (k : Type*) [Field k] [Algebra A k] {d : ℕ} (x : Fin d → S)
    {m : ℕ} (g : Fin m → S) (gen : Algebra.adjoin A (Set.range g) = ⊤)
    (a : A) (ha : algebraMap A k a ≠ 0)
    (integral : ∀ i, IsIntegral (Algebra.adjoin A (Set.range x)) (a • g i)) :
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
  let gBase : Algebra.adjoin A (Set.range x) →+* B :=
    (f.toRingHom.comp (Algebra.adjoin A (Set.range x)).val.toRingHom).codRestrict B
      (fun s => maps s.val s.property)
  have scalar (b : k) : IsIntegral B (algebraMap k (k ⊗[A] S) b) :=
    isIntegral_algebraMap (x := (⟨_, B.algebraMap_mem b⟩ : B))
  have right (s : S) : IsIntegral B (f s) := by
    have hs : s ∈ Algebra.adjoin A (Set.range g) := by rw [gen]; trivial
    refine Algebra.adjoin_induction (p := fun t _ => IsIntegral B (f t)) ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨i,rfl⟩
      have h : IsIntegral B (f (a • g i)) :=
        IsIntegral.map_of_comp_eq gBase f.toRingHom rfl (integral i)
      have eq : f (g i) = algebraMap k (k ⊗[A] S) (algebraMap A k a)⁻¹ * f (a • g i) := by
        rw [Algebra.smul_def, map_mul, f.commutes, IsScalarTower.algebraMap_apply A k (k ⊗[A] S),
          ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      rw [eq]
      exact (scalar _).mul h
    · intro b
      rw [f.commutes,IsScalarTower.algebraMap_apply A k (k ⊗[A] S)]
      exact scalar _
    · intro a b _ _ ha hb
      rw [map_add]
      exact ha.add hb
    · intro a b _ _ ha hb
      rw [map_mul]
      exact ha.mul hb
  apply ringKrullDim_le_of_integral_adjoin (k := k) (f ∘ x)
  constructor
  intro t
  refine TensorProduct.inductionOn t ?_ (fun _ _ ha hb => ha.add hb)
  intro a s
  have eq : a ⊗ₜ[A] s = algebraMap k (k ⊗[A] S) a * f s := by
    change a ⊗ₜ[A] s = (a ⊗ₜ[A] (1 : S)) * ((1 : k) ⊗ₜ[A] s)
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [eq]
  exact (scalar a).mul (right s)
#print axioms ringKrullDim_tensor_le_of_scaled_generators
end Q473Plus.Effect
