import SamplesFiniteTree

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

theorem Stage.actual_layer_max_pool_T06 {K : Type} [Field K]
    {a : Ranked K} {n : ℕ} (s : Stage a n) (h : s.Valid)
    (cost : Option (Fin n) → ℕ)
    (bounded : ∀ i m, (s.actualLabels h (some i)).family.occurs m → m ≤ cost i) :
    ∃ peak : Option (Fin n), cost peak = Finset.univ.sup cost ∧
      ∀ (i : Option (Fin n)) (m : ℕ), (s.actualLabels h (some i)).family.occurs m →
        ∀ (pool : Finset (Fin m)) (l : ℕ),
          Fintype.card (Fin l → ↥pool) ≤ cost peak ^ l := by
  classical
  have nonempty : (Finset.univ : Finset (Option (Fin n))).Nonempty :=
    ⟨none, Finset.mem_univ _⟩
  obtain ⟨peak, _, maxCost⟩ := Finset.exists_max_image Finset.univ cost nonempty
  have peak_eq : cost peak = Finset.univ.sup cost :=
    le_antisymm (Finset.le_sup (f := cost) (Finset.mem_univ peak))
      (Finset.sup_le fun j hj => maxCost j hj)
  refine ⟨peak, peak_eq, ?_⟩
  intro i m hit pool l
  have size : pool.card ≤ m := by
    simpa only [Fintype.card_fin] using pool.card_le_univ
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact Nat.pow_le_pow_left
    (size.trans ((bounded i m hit).trans (maxCost i (Finset.mem_univ i)))) l

#print axioms Stage.actual_layer_max_pool_T06
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
