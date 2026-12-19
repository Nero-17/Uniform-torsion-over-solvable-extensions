import Q473Plus.Effect.SystemInputs
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] (M : X.Modules)
    (V : X.Opens) [Nonempty V] (hv : genericPoint X ∈ V)
    (g : SheafOfModules.over M V ≅ SheafOfModules.unit _)

abbrev genericValue (s : Γ(M,⊤)) : stalkSpace M (genericPoint X) :=
  M.presheaf.germ ⊤ (genericPoint X) trivial s

include hv g in
theorem section_multiple (s w : Γ(M,⊤)) (nz : genericValue M s ≠ 0) :
    ∃ z : X.functionField, genericValue M w = z • genericValue M s := by
  obtain ⟨a,ha⟩ := local_coefficient M V g s
  obtain ⟨b,hb⟩ := local_coefficient M V g w
  have es := coefficient_at_generic M V g hv s a ha
  have ew := coefficient_at_generic M V g hv w b hb
  have hn : (X.presheaf.germ V _ hv a : X.functionField) ≠ 0 := by
    intro h
    apply nz
    rw [genericValue,es,h,zero_smul]
  refine ⟨(X.presheaf.germ V _ hv b : X.functionField) / X.presheaf.germ V _ hv a,?_⟩
  rw [genericValue,genericValue,es,ew,smul_smul,div_mul_cancel₀ _ hn]

def allSectionRatios : Set X.functionField :=
  {z | ∃ s : Γ(M,⊤), genericValue M s ≠ 0 ∧ z ∈ sectionRatios M s}

variable {K : Type} [Field K] (π : X ⟶ Spec (CommRingCat.of K))
include hv g in
theorem ratio_field (s : Γ(M,⊤)) (nz : genericValue M s ≠ 0) :
    letI := baseField π
    IntermediateField.adjoin K (allSectionRatios M) =
      IntermediateField.adjoin K (sectionRatios M s) := by
  letI := baseField π
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨v,hv',w,hw⟩
    obtain ⟨a,ha⟩ := section_multiple M V hv g s v nz
    have mem : a ∈ IntermediateField.adjoin K (sectionRatios M s) :=
      IntermediateField.subset_adjoin K _ ⟨v,ha⟩
    have hn : a ≠ 0 := by
      intro h
      apply hv'
      rw [ha,h,zero_smul]
    have mul : z*a ∈ IntermediateField.adjoin K (sectionRatios M s) := by
      apply IntermediateField.subset_adjoin
      refine ⟨w,?_⟩
      change genericValue M w = z • genericValue M v at hw
      rw [ha,smul_smul] at hw
      exact hw
    exact (mul_div_cancel_right₀ z hn) ▸
      (IntermediateField.adjoin K (sectionRatios M s)).div_mem mul mem
  · exact IntermediateField.adjoin.mono _ _ _ (fun z h => ⟨s,nz,h⟩)
end
end Q473Plus.Effect.Payload
