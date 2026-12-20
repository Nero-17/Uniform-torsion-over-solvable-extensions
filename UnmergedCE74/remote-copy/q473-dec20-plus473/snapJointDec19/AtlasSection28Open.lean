import AtlasSection28Formula
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra L F] {p c n : ℕ}

theorem fractionOpen28 {R : Type} [CommRing R] [Algebra L R] [Algebra R F]
    [IsScalarTower L R F] (z : Fin c → L) (x : Fin p → R) (y : Fin n → F)
    (A B : Fin n → Formula K (Fin p ⊕ Fin c)) (P : Formula K (Fin n ⊕ Fin c))
    (hn : ∀ i, algebraMap R F (chartExpression x (specializeGraphParameter z (B i))) ≠ 0)
    (ha : ∀ i, y i * algebraMap R F (chartExpression x (specializeGraphParameter z (B i))) =
      algebraMap R F (chartExpression x (specializeGraphParameter z (A i))))
    (v : F) (hv : v * chartExpression y (specializeGraphParameter z P) = 1) :
    algebraMap R F (chartExpression x (specializeGraphParameter z (fractionXY28 A B P).1)) ≠ 0 ∧
    v * algebraMap R F (chartExpression x (specializeGraphParameter z (fractionXY28 A B P).1)) =
      algebraMap R F (chartExpression x (specializeGraphParameter z (fractionXY28 A B P).2)) := by
  obtain ⟨hb, h⟩ := fractionXY28_map z x y A B P hn ha
  have hu : chartExpression y (specializeGraphParameter z P) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hv
    exact zero_ne_one hv
  have heq : v = (chartExpression y (specializeGraphParameter z P))⁻¹ := by
    apply mul_right_cancel₀ hu
    rw [hv, inv_mul_cancel₀ hu]
  rw [heq]
  exact fractionInverse28 hb hu h
#print axioms fractionOpen28
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
