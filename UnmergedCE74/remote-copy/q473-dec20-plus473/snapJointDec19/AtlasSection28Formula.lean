import AtlasSection23FractionQuery
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra L F] {p c n : ℕ}

def fractionXY28 (A B : Fin n → Formula K (Fin p ⊕ Fin c)) :
    Formula K (Fin n ⊕ Fin c) → Formula K (Fin p ⊕ Fin c) × Formula K (Fin p ⊕ Fin c)
  | .coeff a => (.coeff a, .coeff 1)
  | .var (.inl i) => (A i, B i)
  | .var (.inr i) => (.var (.inr i), .coeff 1)
  | .add P Q =>
    let u := fractionXY28 A B P
    let v := fractionXY28 A B Q
    (.add (.mul u.1 v.2) (.mul v.1 u.2), .mul u.2 v.2)
  | .sub P Q =>
    let u := fractionXY28 A B P
    let v := fractionXY28 A B Q
    (.sub (.mul u.1 v.2) (.mul v.1 u.2), .mul u.2 v.2)
  | .mul P Q =>
    let u := fractionXY28 A B P
    let v := fractionXY28 A B Q
    (.mul u.1 v.1, .mul u.2 v.2)

theorem fractionXY28_eval (z : Fin c → L) (x : Fin p → F) (y : Fin n → F)
    (A B : Fin n → Formula K (Fin p ⊕ Fin c)) (P : Formula K (Fin n ⊕ Fin c))
    (hn : ∀ i, chartExpression x (specializeGraphParameter z (B i)) ≠ 0)
    (ha : ∀ i, y i * chartExpression x (specializeGraphParameter z (B i)) =
      chartExpression x (specializeGraphParameter z (A i))) :
    chartExpression x (specializeGraphParameter z (fractionXY28 A B P).2) ≠ 0 ∧
    chartExpression y (specializeGraphParameter z P) *
      chartExpression x (specializeGraphParameter z (fractionXY28 A B P).2) =
      chartExpression x (specializeGraphParameter z (fractionXY28 A B P).1) := by
  induction P with
  | coeff a => simp [fractionXY28, specializeGraphParameter, chartExpression]
  | var i =>
    cases i with
    | inl i => exact ⟨hn i, ha i⟩
    | inr i => simp [fractionXY28, specializeGraphParameter, chartExpression]
  | add P Q hp hq | sub P Q hp hq | mul P Q hp hq =>
    simp only [fractionXY28, specializeGraphParameter, chartExpression]
    refine ⟨mul_ne_zero hp.1 hq.1, ?_⟩
    rw [← hp.2, ← hq.2]
    ring
theorem fractionInverse28 {u a b : F} (hb : b ≠ 0) (hu : u ≠ 0) (h : u * b = a) :
    a ≠ 0 ∧ u⁻¹ * a = b := by
  rw [← h]
  exact ⟨mul_ne_zero hu hb, inv_mul_cancel_left₀ hu b⟩

theorem fractionXY28_map {R : Type} [CommRing R] [Algebra L R] [Algebra R F]
    [IsScalarTower L R F] (z : Fin c → L) (x : Fin p → R) (y : Fin n → F)
    (A B : Fin n → Formula K (Fin p ⊕ Fin c)) (P : Formula K (Fin n ⊕ Fin c))
    (hn : ∀ i, algebraMap R F (chartExpression x (specializeGraphParameter z (B i))) ≠ 0)
    (ha : ∀ i, y i * algebraMap R F (chartExpression x (specializeGraphParameter z (B i))) =
      algebraMap R F (chartExpression x (specializeGraphParameter z (A i)))) :
    algebraMap R F (chartExpression x (specializeGraphParameter z (fractionXY28 A B P).2)) ≠ 0 ∧
    chartExpression y (specializeGraphParameter z P) *
      algebraMap R F (chartExpression x (specializeGraphParameter z (fractionXY28 A B P).2)) =
      algebraMap R F (chartExpression x (specializeGraphParameter z (fractionXY28 A B P).1)) := by
  simp only [fractionEvalMap23] at hn ha ⊢
  exact fractionXY28_eval z (algebraMap R F ∘ x) y A B P hn ha
#print axioms fractionXY28_map
#print axioms fractionInverse28
#print axioms fractionXY28_eval
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

