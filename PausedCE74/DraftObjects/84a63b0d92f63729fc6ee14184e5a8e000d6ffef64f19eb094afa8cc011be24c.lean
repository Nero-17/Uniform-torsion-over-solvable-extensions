import SearchRealized
import SamplesSearchChildren

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.realizedBase_recursive (s : Stage a n) (h : s.Valid)
    (good : a.family.FibreAt ℂ)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (ih : ∀ b : Ranked K, Prod.Lex (· < ·) (· < ·) b.rank a.rank →
      b.family.FibreAt ℂ → ∃ B : ℕ, ∀ k, b.family.occurs k → k ≤ B) :
    ∃ N : ℕ, ∀ m, a.family.occurs m → m ≤ N := by
  classical
  have costs : ∀ i : Option (Fin n), ∃ B : ℕ, ∀ k,
      (s.actualLabels h (some i)).family.occurs k → k ≤ B :=
    fun i => ih (s.actualLabels h (some i)) (s.realizedBranch h i).property
      (s.branchComplex h good i)
  obtain ⟨bound, hb⟩ := Classical.axiomOfChoice costs
  refine ⟨Finset.univ.sup bound, s.search_children_bound h avoid bound ?_⟩
  intro i k hk
  apply hb i k
  cases i with
  | none =>
    letI := h.irrBase
    exact a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
      (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2 k hk
  | some j =>
    exact actualSmaller_occurs (s.branch h (some j)) (h.op j.val j.isLt.le).1
      (h.op _ j.isLt).1.isClosed_compl k hk

#print axioms Stage.realizedBase_recursive
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
