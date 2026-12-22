import Q473Plus.Effect.ProjectiveImage
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K J : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) [Nonempty V] (aff : IsAffineOpen V)

include aff in
theorem image_cover (s : J → Γ(X,V)) (cover : (⨆ i, X.basicOpen (s i)) = V) :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    Ideal.span (Set.range fun i => imageEquiv π V (s i)) = ⊤ := by
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  have h : Ideal.span (Set.range s) = ⊤ := by
    apply aff.iSup_basicOpen_eq_self_iff.mp
    refine le_antisymm (iSup_le fun i => X.basicOpen_le _) ?_
    refine cover.ge.trans (iSup_le fun j => ?_)
    exact le_iSup (fun i : Set.range s => X.basicOpen i.val) ⟨s j,Set.mem_range_self j⟩
  change Ideal.span (Set.range ((imageEquiv π V).toRingEquiv.toRingHom ∘ s)) = ⊤
  rw [Set.range_comp, ← Ideal.map_span, h, Ideal.map_top]

theorem image_nonzero (s : Γ(X,V)) [Nonempty (X.basicOpen s)] :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    (imageEquiv π V s : X.functionField) ≠ 0 := by
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  intro e
  have hz : imageEquiv π V s = 0 := Subtype.ext e
  have hs := (map_eq_zero_iff _ (imageEquiv π V).injective).mp hz
  obtain ⟨x,hx⟩ := Classical.choice (inferInstance : Nonempty (X.basicOpen s))
  simp [hs] at hx

include aff in
theorem image_basic (s : Γ(X,V)) [Nonempty (X.basicOpen s)] :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    imageRing π (X.basicOpen s) ≤ Algebra.adjoin K
      (insert (imageEquiv π V s : X.functionField)⁻¹ (imageRing π V : Set X.functionField)) := by
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  let i := homOfLE (X.basicOpen_le s)
  letI := (X.presheaf.map i.op).hom.toAlgebra
  haveI := aff.isLocalization_of_eq_basicOpen s i rfl
  rintro _ ⟨w,rfl⟩
  obtain ⟨⟨r,⟨_,n,rfl⟩⟩,hr⟩ := IsLocalization.surj (Submonoid.powers s) w
  let v := (X.germToFunctionField (X.basicOpen s)).hom
  have aux (z : Γ(X,V)) : v (algebraMap Γ(X,V) Γ(X,X.basicOpen s) z) =
      (imageEquiv π V z : X.functionField) := by
    exact ConcreteCategory.congr_hom (X.presheaf.germ_res i (genericPoint X)
      (((genericPoint_spec X).mem_open_set_iff (X.basicOpen s).isOpen).mpr
        (by simpa using (show Nonempty (X.basicOpen s) from inferInstance)))) z
  have q := congrArg v hr
  change v (w * algebraMap _ _ (s ^ n)) = v (algebraMap _ _ r) at q
  rw [map_mul,map_pow,map_pow,aux,aux] at q
  change v w ∈ _
  rw [← mul_inv_cancel_right₀ (pow_ne_zero n (image_nonzero π V s)) (v w),q,← inv_pow]
  exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (imageEquiv π V r).property))
    (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
end
end Q473Plus.Effect.Payload
