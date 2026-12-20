import SearchStageEnd
import Q473Plus.Effect.ComplexAffine

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

noncomputable def Stage.actualLabels (s : Stage a n) (h : s.Valid) :
    Option (Option (Fin n)) → Ranked K
  | none => a
  | some i => (s.realizedBranch h i).val

theorem Stage.actual_rule (s : Stage a n) (h : s.Valid)
    (good : a.family.FibreAt ℂ)
    (sample : ∀ m, a.family.occurs m →
      sampleCheck (fun y => (s.labels h y).family.occurs) m
        (.project (some none) (stageFibres n))) :
    (∀ i, Prod.Lex (· < ·) (· < ·) (s.actualLabels h (some i)).rank a.rank ∧
      (s.actualLabels h (some i)).family.FibreAt ℂ) ∧
    ∀ m, a.family.occurs m →
      sampleCheck (fun y => (s.actualLabels h y).family.occurs) m
        (.project (some none) (stageFibres n)) := by
  have lift (y : Option (Option (Fin n))) :
      ∀ m, (s.labels h y).family.occurs m → (s.actualLabels h y).family.occurs m := by
    match y with
    | none => exact fun _ hm => hm
    | some none =>
      letI := h.irrBase
      exact a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
        (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2
    | some (some i) =>
      exact actualSmaller_occurs (s.branch h (some i)) (h.op i.val i.isLt.le).1
        (h.op _ i.isLt).1.isClosed_compl
  refine ⟨fun i => ⟨(s.realizedBranch h i).property,s.branchComplex h good i⟩,?_⟩
  intro m hm
  obtain ⟨S,op,eq,base,fib,top⟩ := sample m hm
  exact ⟨S,op,eq,fun hn => lift _ _ (base hn),
    fun xs hi hx ho => lift _ _ (fib xs hi hx ho),top⟩

#print axioms Stage.actual_rule
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
