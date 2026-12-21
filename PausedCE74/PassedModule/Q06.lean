import P06

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine Atlas Atlas.Query

def allChildIndices_Q06 (n : ℕ) : List (Option (Fin n)) :=
  none :: (List.finRange n).map some

theorem allChildIndices_get_Q06 {n : ℕ} (e : Option (Fin n)) :
    ∃ j : Fin (allChildIndices_Q06 n).length, (allChildIndices_Q06 n).get j = e := by
  apply List.mem_iff_get.mp
  cases e with
  | none => exact List.mem_cons_self
  | some i =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, by simp, rfl⟩)

theorem Stage.all_child_bounds_Q06 {K R α k Ω : Type}
    [Field K] [Field k] [Field Ω] [Algebra k Ω] [DecidableEq α] [Encodable α]
    {a : Ranked K} {n p r : ℕ} (s : Stage a n) (h : s.Valid)
    {one : R} {solve : Query R Empty → Bool}
    {chart : α → Query R (Fin r ⊕ Fin p)}
    (c : R → k) (ho : c one = 1)
    (hs : ∀ q, solve q = true ↔ Atlas.Query.holds c q (Empty.elim : Empty → Ω))
    (tag : Option (Fin n) → α)
    (root : ∀ i m, (s.actualLabels h (some i)).family.occurs m →
      chartOccurs c chart Ω (tag i) m)
    (forest : ∀ i, SeedChartTree one solve chart (tag i)) :
    ∀ e : Option (Fin n), ∀ m, (s.actualLabels h (some e)).family.occurs m →
      m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck one solve chart)))
        (tag e) (forest e).derives).val := by
  intro e
  obtain ⟨j, rfl⟩ := allChildIndices_get_Q06 e
  exact s.repeated_tag_bound_P06 h c ho hs tag root forest (allChildIndices_Q06 n)
    (allChildIndices_Q06 n).get (fun _ => rfl) j

#print axioms Stage.all_child_bounds_Q06
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
