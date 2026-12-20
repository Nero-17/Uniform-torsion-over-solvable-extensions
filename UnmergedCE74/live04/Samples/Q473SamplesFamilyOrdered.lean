import Q473SamplesFamilyActual
import Q473SamplesSearchOrdered

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.family_actual_ordered (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (read : ℕ → Option (FiniteProof.Rule (Option (Option (Fin n)))))
    (sound : ∀ i r, read i = some r →
      (∀ p ∈ r.premises, ∀ k, (s.actualLabels h p.1).family.occurs k → k ≤ p.2) →
      ∀ k, (s.actualLabels h r.result.1).family.occurs k → k ≤ r.result.2)
    (trees : ∀ i, ∃ d, Derives read (some i, d))
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ Finset.univ.sup (fun i => (FiniteProof.bound read (some i) (trees i)).val) ∧
    ((Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound read (some (some i)) (trees (some i))).val)) < m →
    ∃ (pool : Finset ℕ) (op : List ℕ → Prop), m = pool.card ∧
      (∀ xs : List ℕ, ∀ hi : xs.length < n, (∀ x ∈ xs, x ∈ pool) → op xs →
        (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs
          (pool.filter (fun x => ¬ op (xs ++ [x]))).card) ∧
      (∀ i ≤ n, ∀ u : Fin i → ↥pool, ¬ op (List.ofFn (fun j => (u j).val))) ∧
      (s.actualLabels h (some none)).family.occurs m ∧
      m ≤ (FiniteProof.bound read (some none) (trees none)).val) := by
  refine ⟨s.family_actual_derived h avoid read sound trees m hm, ?_⟩
  intro large
  exact s.samples_search_ordered h avoid read (fun j => (s.actualLabels h j).family.occurs)
    sound some (fun _ _ hk => hk) trees m hm large

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
