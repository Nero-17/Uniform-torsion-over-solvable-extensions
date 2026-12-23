import Mathlib

open TensorProduct
namespace Q473.WLocal2842

variable (A M B : Type*) [CommRing A] [AddCommGroup M] [Module A M]
  [CommRing B] [Algebra A B] (n : ℕ)

lemma wedge_one (v : Fin n → M) :
    ExteriorAlgebra.baseChangeEquiv A M B
      (1 ⊗ₜ[A] ExteriorAlgebra.ιMulti A n v) =
    ExteriorAlgebra.ιMulti B n (fun i => (1 : B) ⊗ₜ[A] v i) := by
  let f : ExteriorAlgebra A M →ₐ[A] B ⊗[A] ExteriorAlgebra A M :=
    Algebra.TensorProduct.includeRight
  change ExteriorAlgebra.baseChangeEquiv A M B (f (ExteriorAlgebra.ιMulti A n v)) = _
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
    map_list_prod, map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, f, Algebra.TensorProduct.includeRight_apply,
    ExteriorAlgebra.baseChangeEquiv_apply]

lemma degree_image :
    ((⋀[A]^n M).baseChange B).map
      (ExteriorAlgebra.baseChangeEquiv A M B).toLinearEquiv.toLinearMap =
      ⋀[B]^n (B ⊗[A] M) := by
  let u := TensorProduct.mk A B M 1
  have hs : Submodule.span B (Set.range u) = ⊤ := by
    simpa [u, Set.image_univ] using
      (Submodule.baseChange_span (R := A) B (Set.univ : Set M)).symm
  rw [← exteriorPower.ιMulti_span_fixedDegree A n M, Submodule.baseChange_span,
    Submodule.map_span, ← exteriorPower.ιMulti_span_fixedDegree_of_span_eq_top B n
      (B ⊗[A] M) hs]
  apply congrArg (Submodule.span B)
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    exact ⟨u ∘ v, Set.range_comp_subset_range v u, (wedge_one A M B n v).symm⟩
  · rintro ⟨w, hw, rfl⟩
    have h : ∀ i, ∃ x, u x = w i := fun i => hw (Set.mem_range_self i)
    choose v hv using h
    have he : w = u ∘ v := funext fun i => (hv i).symm
    rw [he]
    exact ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, wedge_one A M B n v⟩

noncomputable def wedgeEquiv [Module.Flat A B] :
    B ⊗[A] (⋀[A]^n M) ≃ₗ[B] (⋀[B]^n (B ⊗[A] M)) :=
  (Submodule.toBaseChange.toLinearEquiv B (⋀[A]^n M)).trans
    ((ExteriorAlgebra.baseChangeEquiv A M B).toLinearEquiv.ofSubmodules _ _
      (degree_image A M B n))

theorem atPrime (p : Ideal A) [p.IsPrime] :
    IsLocalizedModule p.primeCompl (TensorProduct.mk A (Localization.AtPrime p) M 1) ∧
    IsLocalizedModule p.primeCompl (TensorProduct.mk A (Localization.AtPrime p) (⋀[A]^n M) 1) ∧
    ∃ e : (Localization.AtPrime p) ⊗[A] (⋀[A]^n M) ≃ₗ[(Localization.AtPrime p)] (⋀[(Localization.AtPrime p)]^n ((Localization.AtPrime p) ⊗[A] M)),
      ∀ v : Fin n → M, e (1 ⊗ₜ[A] exteriorPower.ιMulti A n v) =
        exteriorPower.ιMulti (Localization.AtPrime p) n (fun i => (1 : (Localization.AtPrime p)) ⊗ₜ[A] v i) := by
  refine ⟨inferInstance, inferInstance, wedgeEquiv A M (Localization.AtPrime p) n, ?_⟩
  intro v
  exact Subtype.ext (wedge_one A M (Localization.AtPrime p) n v)

end Q473.WLocal2842
