import Q473SamplesStageOrdered
import SearchChart

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof Atlas Atlas.Query
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.samples_chart_ordered (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    [DecidableEq α] [Encodable α]
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (chart : α → Query R (Fin r ⊕ Fin p))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode (chartCheck one solve chart))) (tag i,d))
    (m : ℕ) (hm : a.family.occurs m)
    (large : (Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag (some i)) (trees (some i))).val)) < m) :
    ∃ (pool : Finset ℕ) (op : List ℕ → Prop), m = pool.card ∧
      (∀ xs : List ℕ, ∀ hi : xs.length < n, (∀ x ∈ xs, x ∈ pool) → op xs →
        (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs
          (pool.filter (fun x => ¬ op (xs ++ [x]))).card) ∧
      (∀ i ≤ n, ∀ u : Fin i → ↥pool, ¬ op (List.ofFn (fun j => (u j).val))) ∧
      (s.actualLabels h (some none)).family.occurs m ∧
      m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag none) (trees none)).val := by
  have child (i : Fin n) (k : ℕ)
      (hk : (s.actualLabels h (some (some i))).family.occurs k) :
      k ≤ Finset.univ.sup (fun j : Fin n =>
        (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag (some j)) (trees (some j))).val) := by
    exact (checkedPlans (parseCode (chartCheck one solve chart)) (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart)) (tag (some i)) (trees (some i)) k
      (root (some i) k hk)).trans
        (Finset.le_sup (f := fun j : Fin n =>
          (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart))) (tag (some j)) (trees (some j))).val) (Finset.mem_univ i))
  obtain ⟨pool, op, size, step, prefixes, exc⟩ :=
    s.samplesOrderedActual h avoid _ m child large hm
  exact ⟨pool, op, size, step, prefixes, exc,
    checkedPlans (parseCode (chartCheck one solve chart)) (chartOccurs c chart Ω) (parse_local _ _ (chart_safe c one ho solve hs chart)) (tag none) (trees none) m (root none m exc)⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


