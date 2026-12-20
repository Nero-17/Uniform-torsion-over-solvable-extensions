import AtlasSection21Glue
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
theorem recover_glue21 {F M : Type} [Field F] [AddCommGroup M] [Module F M] {r m : ℕ}
    (b : Fin r → Module.Basis (Fin m) F M) (h : Fin r → Fˣ)
    (P Q : Fin r → F) (e : ℕ) (i : Fin r) (hn : ∀ j, Q j ≠ 0)
    (cross : ∀ j, P j * (h j : F) * ((b i).det (b j)) ^ e * Q i =
      P i * (h i : F) * Q j) :
    ∃ a : Fin r → F, (∀ j, a j * Q j = P j) ∧
      ∃ (base : Module.Basis (Fin m) F M) (s : F),
        ∀ j, a j = s * ((b j).det base) ^ e / (h j : F) := by
  refine ⟨fun j => P j / Q j, fun j => div_mul_cancel₀ _ (hn j), b i,
    P i / Q i * (h i : F), ?_⟩
  intro j
  have glue : P j / Q j * (h j : F) * ((b i).det (b j)) ^ e =
      P i / Q i * (h i : F) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (hn j) (hn i)]
    exact cross j
  have inv := frame_det19 (b i) (b j) (b j).det
  rw [Module.Basis.det_self] at inv
  apply (eq_div_iff (h j).ne_zero).mpr
  rw [← glue, mul_assoc (_ * (h j : F)), ← mul_pow, ← inv, one_pow, mul_one]
#print axioms recover_glue21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
