import Q473Plus.Effect.CommonPortal
import Q473Plus.Effect.FieldFractionTest

namespace Q473Plus.Effect.Payload
open Atlas
variable {L S : Type} [Field L] [Field S] [Algebra L S] [Encodable L] {n : ℕ}
    (x : Fin n → S) (test : Formula L (Fin n) → Bool)

theorem targetFraction_exists (full : IntermediateField.adjoin L (Set.range x) = ⊤)
    (y : S) : ∃ p : FractionPair L n, representsFraction x p y := by
  classical
  have h : y ∈ IntermediateField.adjoin L (Set.range x) := by rw [full]; trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp h
  by_cases zero : b = 0
  · exact ⟨(.coeff 0,.coeff 1), by simp [representsFraction, chartExpression, zero]⟩
  obtain ⟨p,hp⟩ := expressionCode x a ha
  obtain ⟨q,hq⟩ := expressionCode x b hb
  exact ⟨(p,q), by simp [representsFraction,hp,hq,zero]⟩

def targetFractionCode (i : ℕ) : FractionPair L n :=
  let p := (Encodable.decode (α := FractionPair L n) i).getD (.coeff 0,.coeff 1)
  if test p.2 then (.coeff 0,.coeff 1) else p

def targetFractionEnum (i : ℕ) : S :=
  chartExpression x (targetFractionCode test i).1 /
    chartExpression x (targetFractionCode test i).2

variable (hz : ∀ p, test p = true ↔ chartExpression x p = 0)

include hz in
theorem targetFractionEnum_rep (i : ℕ) :
    representsFraction x (targetFractionCode test i) (targetFractionEnum x test i) := by
  refine ⟨?_,rfl⟩
  unfold targetFractionCode
  dsimp only
  split
  · simp [chartExpression]
  · exact mt (hz _).mpr (by assumption)

include hz in
theorem targetFractionEnum_onto (full : IntermediateField.adjoin L (Set.range x) = ⊤) :
    Function.Surjective (targetFractionEnum x test) := by
  intro y
  obtain ⟨p,hp,eq⟩ := targetFraction_exists x full y
  have good : test p.2 ≠ true := mt (hz _).mp hp
  refine ⟨Encodable.encode p, ?_⟩
  simpa only [targetFractionEnum, targetFractionCode, Encodable.encodek, Option.getD_some,
    ite_eq_right good] using eq.symm

end Q473Plus.Effect.Payload
