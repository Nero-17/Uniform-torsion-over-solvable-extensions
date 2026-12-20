import Q473SamplesFamilyActual
import FiberStageAllPrefixes

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.family_actual_point_prefixes (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (read : ℕ → Option (FiniteProof.Rule (Option (Option (Fin n)))))
    (sound : ∀ i r, read i = some r →
      (∀ p ∈ r.premises, ∀ k, (s.actualLabels h p.1).family.occurs k → k ≤ p.2) →
      ∀ k, (s.actualLabels h r.result.1).family.occurs k → k ≤ r.result.2)
    (trees : ∀ i, ∃ d, Derives read (some i, d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b) :
    k ≤ Finset.univ.sup (fun i => (FiniteProof.bound read (some i) (trees i)).val) ∧
    ((Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound read (some (some i)) (trees (some i))).val)) < k →
      ∀ xs : List ℕ, xs.length ≤ n → ¬ a.family.powers.good s.V points xs.reverse) := by
  constructor
  · apply s.family_actual_derived h avoid read sound trees k
    refine ⟨b, hb, ?_⟩
    first | exact points | exact ⟨points⟩
  · intro large
    apply s.allActualPrefixesAvoid h points hb avoid
    intro i hi
    have child := FiniteProof.correct read (fun j => (s.actualLabels h j).family.occurs)
      sound (some (some i)) (trees (some i)) k hi
    exact (Nat.not_le_of_lt large) (child.trans
      (Finset.le_sup (f := fun j : Fin n =>
        (FiniteProof.bound read (some (some j)) (trees (some j))).val) (Finset.mem_univ i)))

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
