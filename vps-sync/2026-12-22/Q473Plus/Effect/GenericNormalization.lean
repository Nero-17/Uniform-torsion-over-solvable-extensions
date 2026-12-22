import Q473Plus.Effect.NormalizeCoordinates
import Q473Plus.Effect.SpreadDenom
namespace Q473Plus.Effect
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
theorem adjoin_scale {K T ι : Type} [Field K] [CommRing T] [Algebra K T]
    {c : K} (hc : c ≠ 0) (x y : ι → T) (h : ∀ i, y i = c • x i) :
    Algebra.adjoin K (Set.range y) = Algebra.adjoin K (Set.range x) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    rw [h]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    have e : c⁻¹ • y i = x i := by rw [h,inv_smul_smul₀ hc]
    rw [← e]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
theorem generic_normalization {A S : Type} [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Algebra.FiniteType A S] (K : Type) [Field K] [Algebra A K]
    [IsFractionRing A K] [Nontrivial (S ⊗[A] K)] :
    ∃ (d : ℕ) (y : Fin d → S), ringKrullDim (S ⊗[A] K) = d ∧
      Algebra.IsIntegral (Algebra.adjoin K (Set.range (fun i => algebraMap S (S ⊗[A] K) (y i)))) (S ⊗[A] K) := by
  have ft : Algebra.FiniteType K (S ⊗[A] K) := by
    let e : K ⊗[A] S ≃ₐ[K] S ⊗[A] K :=
      AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm A K S).toRingEquiv) (fun _ => rfl)
    exact Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  obtain ⟨d,x,dim,hi⟩ := normalize_coordinates K (S ⊗[A] K)
  obtain ⟨a,ha,y,hy⟩ := generic_coordinates x
  have ne : algebraMap A K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha
  refine ⟨d,y,dim,?_⟩
  rw [adjoin_scale ne x _ (fun i => (hy i).trans (algebraMap_smul K a (x i)).symm)]
  exact hi
#print axioms generic_normalization
end Q473Plus.Effect
