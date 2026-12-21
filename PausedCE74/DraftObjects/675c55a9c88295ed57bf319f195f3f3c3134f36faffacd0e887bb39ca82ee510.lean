import SamplesReachablePlans65
import SamplesEmptyPrefixActualBase

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry

theorem fibreThreshold67 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (cost : Fin n → ℕ)
    (fc : ∀ i k, (s.actualLabels h (some (some i))).family.occurs k → k ≤ cost i)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (large : ∀ i : Fin n, cost i < k) :
    (∀ pref : List ℕ, pref.length ≤ n → ¬ a.family.powers.good s.V points pref.reverse) ∧
    (a.family.powers.basePart s.V).valid b ∧
    (s.actualLabels h (some none)).family.occurs k := by
  classical
  have back : ∀ d : ℕ, ∀ pref : List ℕ, pref.length + d = n →
      ¬ a.family.powers.good s.V points pref.reverse := by
    intro d
    induction d with
    | zero =>
      intro pref len
      have aligned : pref.reverse.length = n := by simpa using len
      have avoidAt : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W pref.reverse.length,
          z ≫ a.family.powers.q pref.reverse.length ≫ a.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ s.V pref.reverse.length := by
        rw [aligned]
        exact avoid
      rintro ⟨hx, hit⟩
      exact avoidAt (a.family.powers.tuple points pref.reverse hx).val
        (by rw [← Category.assoc, (a.family.powers.tuple points pref.reverse hx).property, hb.1]) hit
    | succ d ih =>
      intro pref len
      intro good
      have hi : pref.length < n := by omega
      obtain ⟨full, _, actual, _⟩ := s.fullBadPoolActual h points hb pref hi good
      apply (not_le_of_gt (large ⟨pref.length, hi⟩))
      refine fc ⟨pref.length, hi⟩ k (actual (full.mpr ?_))
      intro x
      simpa only [List.reverse_append] using
        ih (pref ++ [x.val]) (by simp only [List.length_append, List.length_singleton]; omega)
  have down : ∀ pref : List ℕ, pref.length ≤ n →
      ¬ a.family.powers.good s.V points pref.reverse :=
    fun pref le => back (n - pref.length) pref (by omega)
  exact ⟨down, s.emptyPrefix_actualBase h hb points (down [] (Nat.zero_le n))⟩

theorem fibreThresholdMax67 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (cost : Option (Fin n) → ℕ)
    (cap : ∀ i k, (s.actualLabels h (some i)).family.occurs k → k ≤ cost i)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b) :
    k ≤ max (cost none) (Finset.univ.sup (fun i : Fin n => cost (some i))) := by
  rcases le_or_gt k (Finset.univ.sup (fun i : Fin n => cost (some i))) with small | large
  · exact small.trans (le_max_right _ _)
  · have actual := (fibreThreshold67 s h avoid (fun i => cost (some i))
      (fun i => cap (some i)) points hb (fun i => lt_of_le_of_lt
        (Finset.le_sup (f := fun j : Fin n => cost (some j)) (Finset.mem_univ i)) large)).2.2
    exact (cap none k actual).trans (le_max_left _ _)

#print axioms fibreThreshold67
#print axioms fibreThresholdMax67
end Q473Plus.Effect.FiniteProof

