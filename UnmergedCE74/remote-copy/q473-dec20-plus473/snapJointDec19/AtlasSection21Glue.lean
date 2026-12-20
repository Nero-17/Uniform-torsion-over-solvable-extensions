import AtlasSectionDiffBasis19
import AtlasSection21Cross
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
variable {F J M : Type} [Field F] [AddCommGroup M] [Module F M] {m : ℕ}
theorem basis_glue21 (b : J → Module.Basis (Fin m) F M)
    (base : Module.Basis (Fin m) F M) (h : J → Fˣ) (a : J → F)
    (e : ℕ) (i : J) (s : F)
    (val : ∀ j, a j = s * ((b j).det base) ^ e / (h j : F)) :
    ∀ j, a j * (h j : F) * ((b i).det (b j)) ^ e = a i * (h i : F) := by
  intro j
  have change := frame_det19 (b j) base (b i).det
  rw [val j, val i, div_mul_cancel₀ _ (h j).ne_zero, div_mul_cancel₀ _ (h i).ne_zero,
    mul_assoc, ← mul_pow, ← change]

theorem basis_glue_div21 (b : J → Module.Basis (Fin m) F M)
    (base : Module.Basis (Fin m) F M) (h : J → Fˣ) (a : J → F)
    (e : ℕ) (i : J) (s : F)
    (val : ∀ j, a j = s / ((base.det (b j)) ^ e * (h j : F))) :
    ∀ j, a j * (h j : F) * ((b i).det (b j)) ^ e = a i * (h i : F) := by
  apply basis_glue21 b base h a e i s
  intro j
  have inv := frame_det19 (b j) base base.det
  rw [Module.Basis.det_self] at inv
  have nz := right_ne_zero_of_mul_eq_one inv.symm
  rw [val j]
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero e nz) (h j).ne_zero)).mpr
  rw [mul_comm (_ ^ e) (h j : F), ← mul_assoc, div_mul_cancel₀ _ (h j).ne_zero]

  rw [mul_assoc, ← mul_pow, ← inv, one_pow, mul_one]
#print axioms basis_glue21
#print axioms basis_glue_div21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

