import Q473.CountBridge.Splitting

/-! # From one generic piece to a finite cover after shrinking the base -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473.CountBridge

universe u

variable {k : Type u} [Field k]

/-- The graph over the selected parameters meets each product of
nonempty relative opens. Only these irreducible loci require geometry. -/
def MeetsEveryOpen (P : Problem k) (Z : Set P.parameters) (C : Set P.X) : Prop :=
  ∀ U : Set P.parameters, IsOpen U → (Z ∩ U).Nonempty →
    ∀ W : Set P.X, IsOpen W → (C ∩ W).Nonempty →
      ∃ t ∈ Z ∩ U, ∃ x ∈ C ∩ W, P.x x = t.val

/-- One piece, with no covering or disjointness requirement away from
the indicated open of the irreducible source. -/
def GenericPieceInput (k : Type u) [Field k] : Prop :=
  ∀ (P : Problem k), LocallyOfFiniteType P.β → QuasiCompact P.β →
    LocallyOfFiniteType P.x → QuasiCompact P.x →
    (IsOpen P.parameters ∨ IsClosed P.parameters) → IsClosed P.locus →
    ∀ r d, P.rankBelow r d →
    ∀ Z : Set P.parameters, IsClosed Z → IsIrreducible Z →
    ∀ C : Set P.X, IsClosed C → IsIrreducible C → C ⊆ P.locus →
      MeetsEveryOpen P Z C →
      ∃ U : Set P.parameters, IsOpen U ∧ (Z ∩ U).Nonempty ∧
      ∃ W : Set P.X, IsOpen W ∧ (C ∩ W).Nonempty ∧
      ∃ Q : Piece P r, (∀ t ∈ Z ∩ U, t.val ∈ Set.range Q.a) ∧
        ∀ t ∈ Z ∩ U, ∀ x ∈ C ∩ W, P.x x = t.val → x ∈ Set.range Q.j

private def CoveredAfterShrinking (P : Problem k) (r : ℕ)
    (Z : Set P.parameters) (C : Set P.X) : Prop :=
  ∃ U : Set P.parameters, IsOpen U ∧ (Z ∩ U).Nonempty ∧
    ∃ S : Set (Piece P r), S.Finite ∧
      (∀ t ∈ Z ∩ U, ∀ Q ∈ S, t.val ∈ Set.range Q.a) ∧
      ∀ t ∈ Z ∩ U, ∀ x ∈ C, P.x x = t.val → ∃ Q ∈ S, x ∈ Set.range Q.j

private theorem merge_covers {P : Problem k} {r : ℕ}
    {Z : Set P.parameters} (hi : IsIrreducible Z)
    {C A B : Set P.X} (hc : C ⊆ A ∪ B)
    (ha : CoveredAfterShrinking P r Z A) (hb : CoveredAfterShrinking P r Z B) :
    CoveredAfterShrinking P r Z C := by
  obtain ⟨U, hu, hzu, S, hs, hbase, hsrc⟩ := ha
  obtain ⟨V, hv, hzv, T, ht, hbase', hsrc'⟩ := hb
  refine ⟨U ∩ V, hu.inter hv, hi.2 U V hu hv hzu hzv, S ∪ T, hs.union ht, ?_, ?_⟩
  · rintro t ⟨hz, hU, hV⟩ Q (hQ | hQ)
    · exact hbase t ⟨hz, hU⟩ Q hQ
    · exact hbase' t ⟨hz, hV⟩ Q hQ
  · rintro t ⟨hz, hU, hV⟩ x hx he
    rcases hc hx with h | h
    · obtain ⟨Q, hQ, hj⟩ := hsrc t ⟨hz, hU⟩ x h he
      exact ⟨Q, .inl hQ, hj⟩
    · obtain ⟨Q, hQ, hj⟩ := hsrc' t ⟨hz, hV⟩ x h he
      exact ⟨Q, .inr hQ, hj⟩

private theorem shrink_source {P : Problem k} [NoetherianSpace P.X] {r : ℕ}
    {Z : Set P.parameters} (hi : IsIrreducible Z) (hl : IsClosed P.locus)
    (step : ∀ C : Set P.X, IsClosed C → IsIrreducible C → C ⊆ P.locus →
      ∃ W : Set P.X, IsOpen W ∧ (C ∩ W).Nonempty ∧
        CoveredAfterShrinking P r Z (C ∩ W)) :
    CoveredAfterShrinking P r Z P.locus := by
  classical
  have aux (C : Closeds P.X) : (C : Set P.X) ⊆ P.locus →
      CoveredAfterShrinking P r Z (C : Set P.X) := by
    apply wellFounded_lt.induction C
    clear C
    intro C ih hsub
    by_cases hn : (C : Set P.X).Nonempty
    · by_cases hp : IsPreirreducible (C : Set P.X)
      · obtain ⟨W, hw, ⟨x, hx, hxw⟩, hW⟩ := step C C.isClosed ⟨hn, hp⟩ hsub
        let F : Closeds P.X := ⟨Wᶜ, hw.isClosed_compl⟩
        have hlt : C ⊓ F < C := inf_lt_left.mpr fun hh => (hh hx) hxw
        have hF := ih (C ⊓ F) hlt (fun _ h => hsub h.1)
        refine merge_covers hi ?_ hW hF
        intro y hy
        by_cases h : y ∈ W
        · exact .inl ⟨hy, h⟩
        · exact .inr ⟨hy, h⟩
      · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hp
        obtain ⟨A, B, hA, hB, hc, ha, hb⟩ := hp
        lift A to Closeds P.X using hA
        lift B to Closeds P.X using hB
        have hltA : C ⊓ A < C := inf_lt_left.mpr (show ¬ C ≤ A from ha)
        have hltB : C ⊓ B < C := inf_lt_left.mpr (show ¬ C ≤ B from hb)
        refine merge_covers hi ?_ (ih _ hltA (fun _ h => hsub h.1))
          (ih _ hltB (fun _ h => hsub h.1))
        intro x hx
        rcases hc hx with h | h
        · exact .inl ⟨hx, h⟩
        · exact .inr ⟨hx, h⟩
    · exact ⟨Set.univ, isOpen_univ, by simpa using hi.1, ∅, Set.finite_empty,
        fun _ _ _ h => h.elim, fun _ _ x hx _ => (hn ⟨x, hx⟩).elim⟩
  exact aux ⟨P.locus, hl⟩ (Set.Subset.refl _)

theorem GenericPieceInput.splitting (input : GenericPieceInput k) :
    GeometricSplitting k := by
  classical
  intro P hβ hβq hx hxq hpar hl r d hr Z hz hi
  have : AlgebraicGeometry.IsNoetherian P.B := problem_noetherian_base P
  have : AlgebraicGeometry.IsNoetherian P.X := by
    rw [AlgebraicGeometry.isNoetherian_iff]
    exact ⟨LocallyOfFiniteType.isLocallyNoetherian P.x,
      QuasiCompact.compactSpace_of_compactSpace P.x⟩
  have complete : CoveredAfterShrinking P r Z P.locus := by
    apply shrink_source hi hl
    intro C hc hir hsub
    by_cases h : MeetsEveryOpen P Z C
    · obtain ⟨U, hu, hzu, W, hw, hcw, Q, ha, hj⟩ :=
        input P hβ hβq hx hxq hpar hl r d hr Z hz hi C hc hir hsub h
      refine ⟨W, hw, hcw, U, hu, hzu, {Q}, Set.finite_singleton _, ?_, ?_⟩
      · intro t ht R hR
        have he : R = Q := hR
        exact he.symm ▸ ha t ht
      · exact fun t ht x hxc he => ⟨Q, rfl, hj t ht x hxc he⟩
    · simp only [MeetsEveryOpen, not_forall] at h
      obtain ⟨U, hu, hzu, W, hw, hcw, hempty⟩ := h
      exact ⟨W, hw, hcw, U, hu, hzu, ∅, Set.finite_empty, fun _ _ _ hQ => hQ.elim,
        fun t ht x hxc he => (hempty ⟨t, ht, x, hxc, he⟩).elim⟩
  obtain ⟨U, hu, hzu, S, hs, ha, hj⟩ := complete
  letI := hs.fintype
  let e := (Fintype.equivFin ↥S).symm
  refine ⟨U, hu, hzu, ⟨⟨Fintype.card ↥S, fun i => (e i).val,
    fun t ht i => ha t ht _ (e i).property, ?_⟩⟩⟩
  intro t ht x hxc he
  obtain ⟨Q, hQ, hmem⟩ := hj t ht x hxc he
  obtain ⟨i, hiQ⟩ := e.surjective ⟨Q, hQ⟩
  refine ⟨i, ?_⟩
  change x ∈ Set.range (e i).val.j
  rw [hiQ]
  exact hmem

end Q473.CountBridge
