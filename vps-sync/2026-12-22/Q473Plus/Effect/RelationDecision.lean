import Q473Plus.Effect.ZeroCheck
import Q473Plus.Effect.MatrixSound
import Q473Plus.Effect.FieldFractionTest
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}
  [Encodable K] [DecidableEq K]

def relationDecision (x : Fin n → F) (E : List (Formula K (Fin n))) (rel : relations x E)
    (p : Formula K (Fin n)) : {b : Bool // b = true ↔ chartExpression x p = 0} := by
  let C := (Fin E.length → Formula K (Fin n)) ⊕ MatrixCode K n
  let decode := fun k => (Encodable.decode (α := C) k).getD (.inl fun _ => .coeff 0)
  have onto : Function.Surjective decode := fun q => ⟨Encodable.encode q,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  let check : C → Bool := Sum.elim (zeroCheck E p) (matrixCheck E p)
  have yes : (∃ c, zeroCheck E p c = true) ↔ chartExpression x p = 0 := by
    rw [zeroCheck_spec,← rel,RingHom.mem_ker]
    change aeval x (p.poly id) = 0 ↔ _
    rw [expression_aeval]
  have no := matrixCheck_iff x E rel p
  have hit : ∃ c, check c = true := by
    classical
    by_cases h : chartExpression x p = 0
    · obtain ⟨c,hc⟩ := yes.mpr h
      exact ⟨.inl c,hc⟩
    · obtain ⟨c,hc⟩ := no.mpr h
      exact ⟨.inr c,hc⟩
  obtain ⟨c,hc⟩ := certificate decode onto check hit
  cases c with
  | inl c => exact ⟨true,iff_of_true rfl (yes.mp ⟨c,hc⟩)⟩
  | inr c => exact ⟨false,iff_of_false Bool.false_ne_true (no.mp ⟨c,hc⟩)⟩

theorem relationDecision_correct (x : Fin n → F) (E : List (Formula K (Fin n))) (rel : relations x E) :
    IdealTestCorrect E (fun p => (relationDecision x E rel p).val) := by
  intro p
  rw [(relationDecision x E rel p).property,← rel,RingHom.mem_ker]
  exact (congrArg (· = 0) (expression_aeval x p).symm).to_iff

def affineFieldEquality (x : Fin n → F) (E : List (Formula K (Fin n))) (rel : relations x E)
    (code : F → FractionPair K n) (spec : ∀ z, representsFraction x (code z) z) : DecidableEq F :=
  fieldEquality x E rel _ (relationDecision_correct x E rel) code spec

end Q473Plus.Effect.Payload
