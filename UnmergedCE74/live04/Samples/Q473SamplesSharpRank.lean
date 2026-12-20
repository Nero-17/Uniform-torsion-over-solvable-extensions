import SamplesActualBaseLabel
import Q473SamplesOrderedTop

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.sharpRankOrdered (s : Stage a n) (h : s.Valid)
    (good : a.family.FibreAt ℂ)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (ih : ∀ b : Ranked K, Prod.Lex (· < ·) (· < ·) b.rank a.rank →
      b.family.FibreAt ℂ → ∃ B : ℕ, ∀ k, b.family.occurs k → k ≤ B) :
    ∃ (B : ℕ) (cost : Fin n → ℕ),
      (∀ i m, (s.actualLabels h (some (some i))).family.occurs m → m ≤ cost i) ∧
      (∀ m, (s.actualLabels h (some none)).family.occurs m → m ≤ B) ∧
      ∀ m, a.family.occurs m → Finset.univ.sup cost < m →
        (s.actualLabels h (some none)).family.occurs m ∧ m ≤ B ∧
        ∃ (pool : Finset ℕ) (op : List ℕ → Prop), m = pool.card ∧
          (∀ i ≤ n, ∀ u : Fin i → ↥pool, ¬ op (List.ofFn (fun j => (u j).val))) ∧
          (∀ xs : List ℕ, xs.length < n → (∀ x ∈ xs, x ∈ pool) → op xs →
            (a.family.powers.fibrePart s.V xs.length).occurs
              (pool.filter (fun x => ¬ op (xs ++ [x]))).card) ∧
          (¬ op [] → (a.family.powers.basePart s.V).occurs pool.card) := by
  classical
  obtain ⟨B, hb, base⟩ := s.actualBaseLabel_bound h good ih
  have costs : ∀ i : Fin n, ∃ M : ℕ, ∀ k,
      (s.actualLabels h (some (some i))).family.occurs k → k ≤ M :=
    fun i => ih _ (s.realizedBranch h (some i)).property
      (s.branchComplex h good (some i))
  obtain ⟨cost, hc⟩ := Classical.axiomOfChoice costs
  refine ⟨B, cost, hc, hb, ?_⟩
  intro m hm large
  have hf : ∀ i < (stageFibres n).length,
      (s.labels h ((stageFibres n)[i]?.getD (some none))).family =
        a.family.powers.fibrePart s.V i := by
    intro i hi
    rw [List.getElem?_eq_getElem hi]
    simp only [stageFibres,List.getElem_ofFn,Option.getD_some]
    rfl
  have len : (stageFibres n).length = n := by simp [stageFibres]
  have top : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W (stageFibres n).length,
      z ≫ a.family.powers.q (stageFibres n).length ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V (stageFibres n).length := by
    rw [len]
    exact avoid
  have bounds : ∀ i < (stageFibres n).length, ∀ k,
      (s.labels h ((stageFibres n)[i]?.getD (some none))).family.occurs k →
        k ≤ Finset.univ.sup cost := by
    intro i hi k hk
    rw [hf i hi] at hk
    have lt : i < n := by omega
    apply le_trans _ (Finset.le_sup (f := cost) (Finset.mem_univ (⟨i, lt⟩ : Fin n)))
    apply hc ⟨i, lt⟩ k
    exact actualSmaller_occurs (s.branch h (some ⟨i, lt⟩)) (h.op i lt.le).1
      (h.op _ lt).1.isClosed_compl k hk
  obtain ⟨pool, op, size, down, step, _, allBad, exceptional⟩ :=
    projection_ordered_all_prefixes (fun y => (s.labels h y).family)
      none (some none) (stageFibres n) s.V rfl hf top (Finset.univ.sup cost) m
      bounds large hm
  refine ⟨?_, base m exceptional, pool, op, size, ?_, ?_, down⟩
  · letI := h.irrBase
    exact a.reducedBaseChildOccurs s.V a.d.pred h.hd h.dim
      (h.op 0 (Nat.zero_le n)).1 (h.op 0 (Nat.zero_le n)).2 m exceptional
  · intro i hi
    exact allBad i (by omega)
  · intro xs hi mem goodPrefix
    have lt : xs.length < (stageFibres n).length := by omega
    have result := step xs lt mem goodPrefix
    rw [hf xs.length lt] at result
    exact result

#print axioms Stage.sharpRankOrdered
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


