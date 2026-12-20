import AtlasSection22Cross
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra K L] [Algebra L F] {p c : ℕ}

def fractionSubst23 (A : Fin p → Formula K (Fin p ⊕ Fin c)) (B : Formula K (Fin p ⊕ Fin c)) :
    Formula K (Fin p ⊕ Fin c) → Formula K (Fin p ⊕ Fin c) × Formula K (Fin p ⊕ Fin c)
  | .coeff a => (.coeff a, .coeff 1)
  | .var (.inl i) => (A i, B)
  | .var (.inr i) => (.var (.inr i), .coeff 1)
  | .add P Q =>
    let u := fractionSubst23 A B P
    let v := fractionSubst23 A B Q
    (.add (.mul u.1 v.2) (.mul v.1 u.2), .mul u.2 v.2)
  | .sub P Q =>
    let u := fractionSubst23 A B P
    let v := fractionSubst23 A B Q
    (.sub (.mul u.1 v.2) (.mul v.1 u.2), .mul u.2 v.2)
  | .mul P Q =>
    let u := fractionSubst23 A B P
    let v := fractionSubst23 A B Q
    (.mul u.1 v.1, .mul u.2 v.2)

theorem fractionSubst23_eval (z : Fin c → L) (x y : Fin p → F)
    (A : Fin p → Formula K (Fin p ⊕ Fin c)) (B P : Formula K (Fin p ⊕ Fin c))
    (hn : chartExpression x (specializeGraphParameter z B) ≠ 0)
    (ha : ∀ i, y i * chartExpression x (specializeGraphParameter z B) =
      chartExpression x (specializeGraphParameter z (A i))) :
    chartExpression x (specializeGraphParameter z (fractionSubst23 A B P).2) ≠ 0 ∧
    chartExpression y (specializeGraphParameter z P) *
      chartExpression x (specializeGraphParameter z (fractionSubst23 A B P).2) =
      chartExpression x (specializeGraphParameter z (fractionSubst23 A B P).1) := by
  induction P with
  | coeff a => simp [fractionSubst23, specializeGraphParameter, chartExpression]
  | var i =>
    cases i with
    | inl i => exact ⟨hn, ha i⟩
    | inr i => simp [fractionSubst23, specializeGraphParameter, chartExpression]
  | add P Q hp hq | sub P Q hp hq | mul P Q hp hq =>
    simp only [fractionSubst23, specializeGraphParameter, chartExpression]
    refine ⟨mul_ne_zero hp.1 hq.1, ?_⟩
    rw [← hp.2, ← hq.2]
    ring
#print axioms fractionSubst23_eval
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
