import Mathlib
namespace Q473Plus.Dominance
open scoped TensorProduct

theorem finite_lift_pair {k A E : Type} [Field k] [CommRing A] [Algebra k A] [Field E]
    [Algebra k E] (x y : A ⊗[k] E) :
    ∃ (D : Subalgebra k E) (_ : Algebra.FiniteType k D) (u v : A ⊗[k] D),
      Algebra.TensorProduct.map (AlgHom.id k A) D.val u = x ∧
      Algebra.TensorProduct.map (AlgHom.id k A) D.val v = y := by
  have lift (z : A ⊗[k] E) : ∃ s : Set E, s.Finite ∧ ∀ D : Subalgebra k E,
      s ⊆ D → ∃ u : A ⊗[k] D, Algebra.TensorProduct.map (AlgHom.id k A) D.val u = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a e =>
      refine ⟨{e}, Set.finite_singleton e, fun D h => ⟨a ⊗ₜ[k] (⟨e,h rfl⟩ : D), ?_⟩⟩
      rw [Algebra.TensorProduct.map_tmul]
      rfl
    | add _ _ h₁ h₂ =>
      obtain ⟨s,hs,ls⟩ := h₁
      obtain ⟨t,ht,lt⟩ := h₂
      refine ⟨s ∪ t, hs.union ht, ?_⟩
      intro D h
      obtain ⟨u,hu⟩ := ls D (Set.Subset.trans Set.subset_union_left h)
      obtain ⟨v,hv⟩ := lt D (Set.Subset.trans Set.subset_union_right h)
      exact ⟨u + v, by rw [map_add,hu,hv]⟩
  obtain ⟨s,hs,ls⟩ := lift x
  obtain ⟨t,ht,lt⟩ := lift y
  let D := Algebra.adjoin k (s ∪ t)
  obtain ⟨u,hu⟩ := ls D (Set.Subset.trans Set.subset_union_left Algebra.subset_adjoin)
  obtain ⟨v,hv⟩ := lt D (Set.Subset.trans Set.subset_union_right Algebra.subset_adjoin)
  exact ⟨D,Algebra.FiniteType.adjoin_of_finite (hs.union ht),u,v,hu,hv⟩
end Q473Plus.Dominance

namespace Q473Plus.Dominance
theorem specialize_nonzero {k D Ω : Type} [Field k] [CommRing D] [IsDomain D]
    [Algebra k D] [Algebra.FiniteType k D] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (z : D) (hz : z ≠ 0) : ∃ f : D →ₐ[k] Ω, f z ≠ 0 := by
  have : IsJacobsonRing D := isJacobsonRing_of_finiteType (A := k)
  have h : z ∉ (⊥ : Ideal D).jacobson := by
    rw [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_isReduced, Ideal.mem_bot]
    exact hz
  rw [Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨m,⟨_,hm⟩,hn⟩ := h
  letI := Ideal.Quotient.field m
  have : Module.Finite k (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  let j : (D ⧸ m) →ₐ[k] Ω := IsAlgClosed.lift
  refine ⟨j.comp (Ideal.Quotient.mkₐ k m),fun bad => hn ?_⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp (j.injective (bad.trans (map_zero j).symm))
#print axioms specialize_nonzero
end Q473Plus.Dominance

open scoped TensorProduct
namespace Q473Plus.Dominance
variable {k A D Ω : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing D] [Algebra k D] [Field Ω] [Algebra k Ω]
theorem coordinate_test (x : A ⊗[k] D) (hx : x ≠ 0) :
    ∃ z : D, z ≠ 0 ∧ ∀ f : D →ₐ[k] Ω, f z ≠ 0 →
      Algebra.TensorProduct.map (AlgHom.id k A) f x ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis k A
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := D) b
  have ex : ∃ i, e x i ≠ 0 := by
    by_contra! h
    apply hx
    apply e.injective
    rw [map_zero]
    exact Finsupp.ext h
  obtain ⟨i,hi⟩ := ex
  refine ⟨_,hi,?_⟩
  intro f hf hz
  have nat (y : A ⊗[k] D) : f (e y i) =
      TensorProduct.equivFinsuppOfBasisLeft b
        (Algebra.TensorProduct.map (AlgHom.id k A) f y) i := by
    induction y with
    | tmul a d =>
      simp only [e,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,map_smul]
    | add x y h g => simp only [map_add,Finsupp.add_apply,h,g]
  apply hf
  rw [nat,hz]
  simp
#print axioms coordinate_test
theorem all_domains {k A Ω : Type} [Field k] [CommRing A] [Algebra k A]
    [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsDomain (A ⊗[k] Ω)]
    (E : Type) [Field E] [Algebra k E] : IsDomain (A ⊗[k] E) := by
  have : Nontrivial A := (algebraMap A (A ⊗[k] Ω)).domain_nontrivial
  have : Nontrivial (A ⊗[k] E) := by infer_instance
  suffices hnd : NoZeroDivisors (A ⊗[k] E) from NoZeroDivisors.to_isDomain _
  constructor
  intro x y h
  by_contra! hxy
  obtain ⟨D,ft,u,v,rfl,rfl⟩ := finite_lift_pair x y
  let j := Algebra.TensorProduct.map (AlgHom.id k A) D.val
  have inj : Function.Injective j := TensorProduct.map_injective_of_flat_flat
    (AlgHom.id k A).toLinearMap D.val.toLinearMap (fun _ _ h => h) Subtype.val_injective
  have uv : u * v = 0 := inj (by rw [map_mul,map_zero]; exact h)
  obtain ⟨a,ha,au⟩ := coordinate_test (Ω := Ω) u (fun he => hxy.1 (by rw [he,map_zero]))
  obtain ⟨b,hb,bv⟩ := coordinate_test (Ω := Ω) v (fun he => hxy.2 (by rw [he,map_zero]))
  obtain ⟨f,hf⟩ := specialize_nonzero (k := k) (Ω := Ω) (a*b) (mul_ne_zero ha hb)
  rw [map_mul] at hf
  exact mul_ne_zero (au f (left_ne_zero_of_mul hf)) (bv f (right_ne_zero_of_mul hf))
    (by rw [← map_mul,uv,map_zero])
#print axioms all_domains
end Q473Plus.Dominance
namespace Q473Plus.Dominance
open AlgebraicGeometry CategoryTheory
theorem geometric_integral_of_domain {k A Ω : Type} [Field k] [CommRing A] [Algebra k A]
    [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsDomain (A ⊗[k] Ω)] :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  refine ⟨?_⟩
  rw [geometrically_iff_of_commRing]
  intro E _ _ Y fst snd h
  have : IsIntegral (Spec (CommRingCat.of (A ⊗[k] E))) :=
    (affine_isIntegral_iff _).mpr (all_domains (Ω := Ω) (k := k) (A := A) E)
  exact IsIntegral.of_isIso ((pullbackSpecIso k A E).inv ≫ h.isoPullback.inv)
#print axioms geometric_integral_of_domain
end Q473Plus.Dominance
