import AtlasSectionRegularFormula19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
theorem cleared_sections19 {K F J M I : Type} [Field K] [Field F] [Algebra K F]
    [AddCommGroup M] [Module F M] [Fintype I] [DecidableEq I]
    (A : J → Subalgebra K F) (num den inv : ∀ j, A j)
    (hu : ∀ j, den j * inv j = 1)
    (i : J) (h : J → Fˣ) (e : ℕ) (b : J → Module.Basis I F M)
    (T : J → Matrix I I F)
    (mat : ∀ j k, b j k = ∑ l, T j l k • b i l)
    (cross : ∀ j, (num j : F) * (h j : F) * (T j).det ^ e * (den i : F) =
      (num i : F) * (h i : F) * (den j : F))
    (nz : (num i : F) ≠ 0) (N : F) :
    ∃ (a : ∀ j, A j) (d : F), (a i : F) * d = N ∧
      ∀ j, (a j : F) * (h j : F) * ((b i).det (b j)) ^ e =
        (a i : F) * (h i : F) := by
  obtain ⟨a,ha⟩ := section_local_quotient19 A num den inv hu
  have hn (j : J) : (den j : F) ≠ 0 := by
    have h1 : (den j : F) * (inv j : F) = 1 :=
      congrArg (fun x : A j => (x : F)) (hu j)
    exact left_ne_zero_of_mul_eq_one h1
  have hi : (a i : F) ≠ 0 := by rw [(ha i).1]; exact div_ne_zero nz (hn i)
  refine ⟨a,N / (a i : F),?_,?_⟩
  · rw [mul_div_cancel₀ _ hi]
  intro j
  rw [(ha j).1,(ha i).1,basis_det_of_expansion19 _ _ (T j) (mat j)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_eq_div_iff (hn j) (hn i)]
  exact cross j
#print axioms cleared_sections19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
