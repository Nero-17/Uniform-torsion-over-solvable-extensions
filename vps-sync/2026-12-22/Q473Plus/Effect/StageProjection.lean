import Q473Plus.Effect.RealizedBranch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry CategoryTheory
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}
theorem Stage.realizedProjection (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n) :
    let P : Ranked K → Prop := fun _ => True
    let c : Candidate (Subtype P) := Candidate.projection n
      ⟨(s.realizedBranch h none).val,trivial⟩
      (fun j => ⟨(s.realizedBranch h (some j)).val,trivial⟩)
    realizedStep P ⟨a,trivial⟩ c ∧ Candidate.decreases (measure P) ⟨a,trivial⟩ c = true := by
  intro P c
  constructor
  · refine ⟨s.V,?_,?_,avoid⟩
    · letI := h.irrBase
      exact a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim (h.op 0 (Nat.zero_le n)).1
        (h.op 0 (Nat.zero_le n)).2
    · intro i
      exact actualSmaller_occurs (s.branch h (some i)) (h.op i.val i.isLt.le).1
        (h.op _ i.isLt).1.isClosed_compl
  · simp only [c,Candidate.decreases,Bool.and_eq_true_iff,decide_eq_true_eq]
    exact ⟨Candidate.drops_complete (measure P) (s.realizedBranch h none).property,
      fun i => Candidate.drops_complete (measure P) (s.realizedBranch h (some i)).property⟩
#print axioms Stage.realizedProjection
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
