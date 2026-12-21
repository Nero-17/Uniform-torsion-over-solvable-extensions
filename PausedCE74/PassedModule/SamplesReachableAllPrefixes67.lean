import SamplesReachablePlans65
import SamplesEmptyPrefixActualBase

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry
variable {α β : Type} [DecidableEq α] [Encodable α]
variable (parse : ℕ → Option (α × List (Strata α))) (label : β → α)
    (r : β → β → Prop) (wf : WellFounded r)
    (step : ∀ x, ∃ j ps, parse j = some (label x, ps) ∧
      ∀ c ∈ ps.flatMap support, ∃ y, r y x ∧ label y = c)

include wf step in
theorem reachableAllPrefixes67
    (occurs : α → ℕ → Prop)
    (safe : ∀ j a ps, parse j = some (a,ps) → ∀ k, occurs a k →
      ∃ p ∈ ps, Q473Plus.Effect.Represents (fun c m => m = 0 ∨ occurs c m) p k)
    {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid) (node : Option (Fin n) → β)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (root : ∀ i k, (s.actualLabels h (some i)).family.occurs k → occurs (label (node i)) k) :
    ∃ trees : ∀ i, ∃ d, Derives (readPlans parse) (label (node i), d),
      let M := Finset.univ.sup (fun i =>
        (FiniteProof.bound (readPlans parse) (label (node i)) (trees i)).val)
      (∀ i k, (s.actualLabels h (some i)).family.occurs k → k ≤ M) ∧
      ∀ {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
        (points : Fin k ↪ a.family.points b), a.family.valid b →
        M < k →
        (∀ pref : List ℕ, pref.length ≤ n →
          ¬ a.family.powers.good s.V points pref.reverse) ∧
        (a.family.powers.basePart s.V).valid b ∧
        (s.actualLabels h (some none)).family.occurs k := by
  obtain ⟨trees, bounds, descend⟩ :=
    reachableStageRoots65 parse label r wf step occurs safe s h node root
  refine ⟨trees, bounds, ?_⟩
  intro b k points hb large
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
      apply descend points hb pref (by omega) large
      intro x
      simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using
        ih (pref ++ [x.val]) (by simp only [List.length_append, List.length_singleton]; omega)
  have down : ∀ pref : List ℕ, pref.length ≤ n →
      ¬ a.family.powers.good s.V points pref.reverse :=
    fun pref le => back (n - pref.length) pref (by omega)
  exact ⟨down, s.emptyPrefix_actualBase h hb points (down [] (Nat.zero_le n))⟩

#print axioms reachableAllPrefixes67
end Q473Plus.Effect.FiniteProof
