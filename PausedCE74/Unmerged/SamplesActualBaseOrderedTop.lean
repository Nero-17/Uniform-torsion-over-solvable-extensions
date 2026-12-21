import SamplesActualBaseLabel
import Q473SamplesOrderedTop

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.actualBaseOrderedTop (s : Stage a n) (h : s.Valid)
    (good : a.family.FibreAt ℂ)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (ih : ∀ b : Ranked K, Prod.Lex (· < ·) (· < ·) b.rank a.rank →
      b.family.FibreAt ℂ → ∃ B : ℕ, ∀ k, b.family.occurs k → k ≤ B) :
    ∃ N : ℕ, ∀ m, a.family.occurs m → m ≤ N := by
  classical
  obtain ⟨B, _, base⟩ := s.actualBaseLabel_bound h good ih
  have costs : ∀ i : Fin n, ∃ M : ℕ, ∀ k,
      (s.actualLabels h (some (some i))).family.occurs k → k ≤ M :=
    fun i => ih _ (s.realizedBranch h (some i)).property
      (s.branchComplex h good (some i))
  obtain ⟨cost, hc⟩ := Classical.axiomOfChoice costs
  refine ⟨max B (Finset.univ.sup cost), ?_⟩
  intro m hm
  by_cases small : m ≤ Finset.univ.sup cost
  · exact small.trans (le_max_right _ _)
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
  obtain ⟨_, _, _, _, _, _, _, exceptional⟩ :=
    projection_ordered_all_prefixes (fun y => (s.labels h y).family)
      none (some none) (stageFibres n) s.V rfl hf top (Finset.univ.sup cost) m
      bounds (Nat.lt_of_not_ge small) hm
  exact (base m exceptional).trans (le_max_left _ _)

#print axioms Stage.actualBaseOrderedTop
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
