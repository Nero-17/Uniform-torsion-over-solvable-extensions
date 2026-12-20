import AtlasSectionFourDifferentials19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
theorem section_local_quotient19
    {K F J : Type} [Field K] [Field F] [Algebra K F]
    (A : J → Subalgebra K F)
    (num den inv : ∀ j, A j)
    (hu : ∀ j, den j * inv j = 1) :
    ∃ a : ∀ j, A j, ∀ j,
      (a j : F) = (num j : F) / (den j : F) ∧
      a j * den j = num j := by
  refine ⟨fun j => num j * inv j, ?_⟩
  intro j
  have hmul : num j * inv j * den j = num j := by
    rw [mul_assoc, mul_comm (inv j), hu j, mul_one]
  have hden : (den j : F) ≠ 0 := by
    have h : (den j : F) * (inv j : F) = 1 :=
      congrArg (fun x : A j => (x : F)) (hu j)
    exact left_ne_zero_of_mul_eq_one h
  refine ⟨(eq_div_iff hden).2 ?_, hmul⟩
  exact congrArg (fun x : A j => (x : F)) hmul

theorem basis_det_of_expansion19
    {F M I : Type*} [Field F] [AddCommGroup M] [Module F M]
    [Fintype I] [DecidableEq I]
    (b c : Module.Basis I F M) (A : Matrix I I F)
    (h : ∀ j, c j = ∑ i, A i j • b i) :
    b.det c = A.det := by
  rw [Module.Basis.det_apply]
  congr 1
  ext i j
  rw [Module.Basis.toMatrix_apply, h j]
  simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply]
#print axioms section_local_quotient19
#print axioms basis_det_of_expansion19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
