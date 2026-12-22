import AtlasSectionRatioJoin19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
theorem frame_det_cross19 {F J W : Type} [Field F] [AddCommGroup W] [Module F W]
    (h t : J → Fˣ) (a δ : J → F) (i : J) (e : ℕ) (ω : J → W)
    (hne : ω i ≠ 0)
    (norm : ∀ j, (t i : F) • ω i = (t j : F) • ω j)
    (change : ∀ j, ω j = δ j • ω i)
    (glue : ∀ j, a j * (h j : F) * δ j ^ e = a i * (h i : F)) :
    ∀ j, a j * chartFactor h t (-1,e) i = a i * chartFactor h t (-1,e) j := by
  apply sectionFrameRatio19 h t a e i (fun j => (t j : F) / (t i : F)) (fun _ => rfl)
  intro j
  have eq := norm j
  rw [change j, ← mul_smul] at eq
  have val : (t i : F) = (t j : F) * δ j := (smul_left_injective F hne) eq
  have one : δ j * ((t j : F) / (t i : F)) = 1 := by
    rw [← mul_div_assoc, mul_comm, ← val, div_self (t i).ne_zero]
  rw [← glue j, mul_assoc (a j * (h j : F)), ← mul_pow, one, one_pow, mul_one]
#print axioms frame_det_cross19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
