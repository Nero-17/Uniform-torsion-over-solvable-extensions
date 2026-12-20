import Q473SamplesStageOrdered
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.a08_actual_ordered (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (read : ℕ → Option (FiniteProof.Rule (Option (Option (Fin n)))))
    (sound : ∀ i r, read i = some r →
      (∀ p ∈ r.premises, ∀ k, (s.actualLabels h p.1).family.occurs k → k ≤ p.2) →
      ∀ k, (s.actualLabels h r.result.1).family.occurs k → k ≤ r.result.2)
    (trees : ∀ i, ∃ d, Derives read (some i, d))
    (m : ℕ) (hm : a.family.occurs m)
    (large : (Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound read (some (some i)) (trees (some i))).val)) < m) :
    ∃ (pool : Finset ℕ) (op : List ℕ → Prop), m = pool.card ∧
      (∀ xs : List ℕ, ∀ hi : xs.length < n, (∀ x ∈ xs, x ∈ pool) → op xs →
        (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs
          (pool.filter (fun x => ¬ op (xs ++ [x]))).card) ∧
      (∀ i ≤ n, ∀ u : Fin i → ↥pool, ¬ op (List.ofFn (fun j => (u j).val))) ∧
      (s.actualLabels h (some none)).family.occurs m ∧
      m ≤ (FiniteProof.bound read (some none) (trees none)).val := by
  have child (i : Fin n) (k : ℕ)
      (hk : (s.actualLabels h (some (some i))).family.occurs k) :
      k ≤ Finset.univ.sup (fun j : Fin n =>
        (FiniteProof.bound read (some (some j)) (trees (some j))).val) := by
    exact (FiniteProof.correct read (fun j => (s.actualLabels h j).family.occurs) sound (some (some i)) (trees (some i)) k
      hk).trans
        (Finset.le_sup (f := fun j : Fin n =>
          (FiniteProof.bound read (some (some j)) (trees (some j))).val) (Finset.mem_univ i))
  obtain ⟨pool, op, size, step, prefixes, exc⟩ :=
    s.samplesOrderedActual h avoid _ m child large hm
  exact ⟨pool, op, size, step, prefixes, exc,
    FiniteProof.correct read (fun j => (s.actualLabels h j).family.occurs) sound (some none) (trees none) m exc⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

