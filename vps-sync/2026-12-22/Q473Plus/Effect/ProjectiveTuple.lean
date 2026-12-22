import Q473Plus.Effect.ImageBasic
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {I K J : Type} [Fintype I] [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)]

theorem image_mono {U V : X.Opens} [Nonempty U] [Nonempty V] (le : U ≤ V) :
    letI := baseField π
    imageRing π V ≤ imageRing π U := by
  rintro _ ⟨s,rfl⟩
  refine ⟨X.presheaf.map (homOfLE le).op s,?_⟩
  exact ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE le) (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
      (by simpa using (show Nonempty U from inferInstance)))) s

theorem projective_tuple (idx : J → live g) (U : J → X.Opens) [∀ j, Nonempty (U j)]
    (sub : ∀ j, U j ≤ projectiveOpen g (idx j)) (t : J → X.functionFieldˣ) (i : live g) :
    letI := baseField π
    let A := fun j => imageRing π (U j)
    ∃ H ∈ tupleSpace A (fun j => pivots g (idx j)) t (1,0),
      H.1 = (pivots g i : X.functionField)⁻¹ := by
  letI := baseField π
  let A := fun j => imageRing π (U j)
  let h := fun j => pivots g (idx j)
  have hm : (pivots g i : X.functionField)⁻¹ ∈ chartSpace A h t (1,0) := by
    intro j
    letI : Nonempty (projectiveOpen g (idx j)) := (idx j).property
    apply image_mono π (sub j)
    rw [projective_image π g (idx j)]
    simp only [chartFactor,h,zpow_one,zpow_zero,mul_one,mul_comm (pivots g i : X.functionField)⁻¹,← div_eq_mul_inv]
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  exact ⟨_,⟨⟨_,hm⟩,rfl⟩,rfl⟩
end
end Q473Plus.Effect.Payload
