import Q473Plus.Effect.GlobalIndependent
import s11_2832_aux_germmono

namespace Q473.SystemBasis2832
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload

variable {X : Scheme.{0}} [IsIntegral X] {K I : Type} [Field K] [Fintype I]
  (π : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules)

theorem basis_ratios (line : isLineModule M) :
    letI := globalScalars π M
    letI := baseField π
    ∀ (b : Module.Basis I K Γ(M,⊤)) (j : I),
      ∃ a : I → X.functionField,
        (∀ i, genericValue M (b i) = a i • genericValue M (b j)) ∧
        a j = 1 ∧
        IntermediateField.adjoin K (Set.range a) =
          IntermediateField.adjoin K (allSectionRatios M) := by
  letI := globalScalars π M
  letI := baseField π
  intro b j
  obtain ⟨V,hv,⟨g⟩⟩ := line (genericPoint X)
  letI : Nonempty V := ⟨⟨genericPoint X,hv⟩⟩
  have nz : genericValue M (b j) ≠ 0 := by
    intro h
    apply b.ne_zero j
    apply Q473.GermMono2832.genericValue_injective M line
    rw [h]
    change 0 = M.presheaf.germ ⊤ (genericPoint X) trivial (0 : Γ(M,⊤))
    rw [map_zero]
  choose a ha using fun i => section_multiple M V hv g (b j) (b i) nz
  refine ⟨a,ha,smul_left_injective X.functionField nz
    ((ha j).symm.trans (one_smul X.functionField _).symm),?_⟩
  rw [ratio_field M V hv g π (b j) nz]
  apply le_antisymm
  · apply IntermediateField.adjoin.mono
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,ha i⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨w,hw⟩
    let A := IntermediateField.adjoin K (Set.range a)
    have mem : (∑ i, algebraMap K X.functionField (b.repr w i) * a i) ∈ A := by
      apply A.sum_mem
      intro i _
      exact A.mul_mem (A.algebraMap_mem _) (IntermediateField.subset_adjoin K _ ⟨i,rfl⟩)
    have e := congrArg (M.presheaf.germ ⊤ (genericPoint X) trivial) (b.sum_repr w)
    rw [map_sum, hw] at e
    have hh : ∀ i, M.presheaf.germ ⊤ (genericPoint X) trivial (b i) =
        a i • M.presheaf.germ ⊤ (genericPoint X) trivial (b j) := ha
    have eq : (∑ i, algebraMap K X.functionField (b.repr w i) * a i) = z := by
      apply smul_left_injective X.functionField nz
      change (∑ i, algebraMap K X.functionField (b.repr w i) * a i) •
        genericValue M (b j) = z • genericValue M (b j)
      rw [Finset.sum_smul]
      refine Eq.trans ?_ e
      apply Finset.sum_congr rfl
      intro i _
      exact ((global_germ π M (b.repr w i) (b i)).trans
        ((congrArg (fun v => algebraMap K X.functionField (b.repr w i) • v) (hh i)).trans
          (smul_smul _ _ _))).symm
    rw [← eq]
    exact mem

end Q473.SystemBasis2832
#print axioms Q473.SystemBasis2832.basis_ratios
