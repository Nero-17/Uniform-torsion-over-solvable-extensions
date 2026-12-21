import A1010
import SearchRealized

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.samplesBase_eq (s : Stage a n) (h : s.Valid) :
    (s.labels h (some none)).family = a.family.powers.basePart s.V := by
  rfl

theorem Stage.samplesBase_realized (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (M m : ℕ) (bounds : ∀ i : Fin n, ∀ k,
      (a.family.powers.fibrePart s.V i.val).occurs k → k ≤ M)
    (large : M < m) (hm : a.family.occurs m) :
    (s.actualLabels h (some none)).family.occurs m := by
  letI := h.irrBase
  apply a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
    (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2
  have hf : ∀ i < (stageFibres n).length,
      (s.labels h ((stageFibres n)[i]?.getD (some none))).family =
        a.family.powers.fibrePart s.V i := by
    intro i hi
    rw [List.getElem?_eq_getElem hi]
    simp only [stageFibres,List.getElem_ofFn,Option.getD_some]
    rfl
  refine projection_exceptional_sample (fun y => (s.labels h y).family)
    none (some none) (stageFibres n) s.V (s.samplesBase_eq h) hf ?_ M m ?_ large hm
  · rw [show (stageFibres n).length = n by simp [stageFibres]]
    exact avoid
  · intro i hi k hk
    change (s.labels h ((stageFibres n)[i]?.getD (some none))).family.occurs k at hk
    rw [hf i hi] at hk
    exact bounds ⟨i, by simpa [stageFibres] using hi⟩ k hk

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
