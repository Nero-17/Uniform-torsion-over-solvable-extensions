import Q473SamplesOrderedTop
import SearchRealized

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.samplesOrdered (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (M m : ℕ) (bounds : ∀ i : Fin n, ∀ k,
      (a.family.powers.fibrePart s.V i.val).occurs k → k ≤ M)
    (large : M < m) (hm : a.family.occurs m) :
    ∃ (pool : Finset ℕ) (op : List ℕ → Prop), m = pool.card ∧
      (∀ xs : List ℕ, xs.length < n → (∀ x ∈ xs, x ∈ pool) → op xs →
        (a.family.powers.fibrePart s.V xs.length).occurs
          (pool.filter (fun x => ¬ op (xs ++ [x]))).card) ∧
      (∀ i ≤ n, ∀ u : Fin i → ↥pool, ¬ op (List.ofFn (fun j => (u j).val))) ∧
      (s.actualLabels h (some none)).family.occurs m := by
  have len : (stageFibres n).length = n := by simp [stageFibres]
  have hf : ∀ i < (stageFibres n).length,
      (s.labels h ((stageFibres n)[i]?.getD (some none))).family =
        a.family.powers.fibrePart s.V i := by
    intro i hi
    rw [List.getElem?_eq_getElem hi]
    simp only [stageFibres,List.getElem_ofFn,Option.getD_some]
    rfl
  have av : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W (stageFibres n).length,
      z ≫ a.family.powers.q (stageFibres n).length ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V (stageFibres n).length := by
    rw [len]
    exact avoid
  have bd : ∀ i < (stageFibres n).length, ∀ k,
      (s.labels h ((stageFibres n)[i]?.getD (some none))).family.occurs k → k ≤ M := by
    intro i hi k hk
    rw [hf i hi] at hk
    exact bounds ⟨i, by omega⟩ k hk
  obtain ⟨pool, op, size, _, step, _, allPrefixes, exc⟩ :=
    projection_ordered_all_prefixes (fun y => (s.labels h y).family)
      none (some none) (stageFibres n) s.V rfl hf av M m bd large hm
  refine ⟨pool, op, size, ?_, ?_, ?_⟩
  · intro xs hi mem good
    have lt : xs.length < (stageFibres n).length := by omega
    rw [← hf xs.length lt]
    exact step xs lt mem good
  · rw [len] at allPrefixes
    exact allPrefixes
  · letI := h.irrBase
    apply a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
      (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2
    exact exc

theorem Stage.samplesOrderedActual (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (M m : ℕ) (bounds : ∀ i : Fin n, ∀ k,
      (s.actualLabels h (some (some i))).family.occurs k → k ≤ M)
    (large : M < m) (hm : a.family.occurs m) :
    ∃ (pool : Finset ℕ) (op : List ℕ → Prop), m = pool.card ∧
      (∀ xs : List ℕ, ∀ hi : xs.length < n, (∀ x ∈ xs, x ∈ pool) → op xs →
        (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs
          (pool.filter (fun x => ¬ op (xs ++ [x]))).card) ∧
      (∀ i ≤ n, ∀ u : Fin i → ↥pool, ¬ op (List.ofFn (fun j => (u j).val))) ∧
      (s.actualLabels h (some none)).family.occurs m := by
  have transfer (i : Fin n) (k : ℕ) (hk : (a.family.powers.fibrePart s.V i.val).occurs k) :
      (s.actualLabels h (some (some i))).family.occurs k :=
    actualSmaller_occurs (s.branch h (some i)) (h.op i.val i.isLt.le).1
      (h.op _ i.isLt).1.isClosed_compl k hk
  obtain ⟨pool, op, size, step, prefixes, exc⟩ :=
    s.samplesOrdered h avoid M m (fun i k hk => bounds i k (transfer i k hk)) large hm
  refine ⟨pool, op, size, ?_, prefixes, exc⟩
  intro xs hi mem good
  exact transfer ⟨xs.length, hi⟩ _ (step xs hi mem good)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

