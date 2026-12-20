import SearchRealized
import Q473SamplesCanonical

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}
set_option maxHeartbeats 2400000

theorem Stage.samplesActualSup (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (cost : Option (Fin n) → ℕ)
    (children : ∀ i m, (s.actualLabels h (some i)).family.occurs m → m ≤ cost i) :
    ∀ m, (s.actualLabels h none).family.occurs m → m ≤ Finset.univ.sup cost := by
  let M := Finset.univ.sup cost
  have upper (i : Option (Fin n)) (m : ℕ)
      (hm : (s.actualLabels h (some i)).family.occurs m) : m ≤ M :=
    (children i m hm).trans (Finset.le_sup (f := cost) (Finset.mem_univ i))
  have base : ∀ m, (a.family.powers.basePart s.V).occurs m → m ≤ M := by
    letI := h.irrBase
    intro m hm
    apply upper none m
    exact a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
      (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2 m hm
  have fibre : ∀ i < n, ∀ m, (a.family.powers.fibrePart s.V i).occurs m → m ≤ M := by
    intro i hi m hm
    apply upper (some ⟨i, hi⟩) m
    exact actualSmaller_occurs (s.branch h (some ⟨i, hi⟩)) (h.op i hi.le).1
      (h.op _ hi).1.isClosed_compl m hm
  intro m hm
  exact (projection_bound_canonical_children a.family n s.V avoid M M base fibre m hm).trans
    (max_le le_rfl le_rfl)

#print axioms Stage.samplesActualSup
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
