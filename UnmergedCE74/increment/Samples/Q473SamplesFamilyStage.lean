import Q473SamplesFamilyBound
import SearchRealized

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.family_stage_bound (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (cost : Option (Option (Fin n)) → ℕ)
    (base : ∀ k, (s.actualLabels h (some none)).family.occurs k → k ≤ cost (some none))
    (children : ∀ j ∈ stageFibres n, ∀ k, (s.labels h j).family.occurs k → k ≤ cost j)
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ max (cost (some none)) ((Finset.range n).sup
      (fun i => cost ((stageFibres n)[i]?.getD (some none)))) := by
  letI := h.irrBase
  refine projection_canonical_reindexed_bounds a.family n s.V avoid
    (fun y => (s.labels h y).family) id (some none) (stageFibres n)
    (by simp [stageFibres]) rfl ?_ cost ?_ m hm
  · intro i hi
    have lt : i < (stageFibres n).length := by simpa [stageFibres] using hi
    rw [List.map_id, List.getElem?_eq_getElem lt]
    simp only [stageFibres, List.getElem_ofFn, Option.getD_some]
    rfl
  · intro j hj k hk
    rcases List.mem_cons.mp hj with rfl | hj
    · apply base k
      apply a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
        (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2
      exact hk
    · exact children j hj k hk

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
