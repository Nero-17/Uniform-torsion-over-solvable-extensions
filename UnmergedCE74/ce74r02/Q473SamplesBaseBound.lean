import Q473SamplesCanonical
import SearchRealized

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.samplesBaseBound (s : Stage a n) (h : s.Valid) (B : ℕ)
    (recBound : ∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B) :
    ∀ k, (a.family.powers.basePart s.V).occurs k → k ≤ B := by
  letI := h.irrBase
  intro k hk
  apply recBound k
  exact a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
    (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2 k hk

theorem Stage.samplesCanonicalRealized (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (B M : ℕ)
    (recBound : ∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ B)
    (recFibres : ∀ i : Fin n, ∀ k,
      (s.actualLabels h (some (some i))).family.occurs k → k ≤ M)
    (m : ℕ) (hm : a.family.occurs m) : m ≤ max B M := by
  refine projection_bound_canonical_children a.family n s.V avoid B M
    (s.samplesBaseBound h B recBound) ?_ m hm
  intro i hi k hk
  apply recFibres ⟨i, hi⟩ k
  exact actualSmaller_occurs (s.branch h (some ⟨i, hi⟩))
    (h.op i hi.le).1 (h.op _ hi).1.isClosed_compl k hk

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
