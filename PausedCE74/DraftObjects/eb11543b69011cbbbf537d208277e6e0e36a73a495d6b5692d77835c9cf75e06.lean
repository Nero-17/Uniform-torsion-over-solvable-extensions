import FiberStageAppend

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical

theorem Stage.q04_realize_bad_blocks {K : Type} [Field K] {a : Ranked K} {n m l : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (pool : Finset (Fin m)) (indices : List (Option (Fin n)))
    (block : Fin indices.length → Finset (Fin l → ↥pool))
    (prefix : Fin indices.length → List ℕ)
    (short : ∀ j, (prefix j).length < n)
    (label : ∀ j, indices.get j = some ⟨(prefix j).length, short j⟩)
    (good : ∀ j, a.family.powers.good s.V points (prefix j).reverse)
    (pos : Fin indices.length → Fin l)
    (fixed : ∀ j, ∀ x y : ↥(block j), ∀ t, t ≠ pos j → x.val t = y.val t)
    (bad : ∀ j, ∀ x : ↥(block j), ¬ a.family.powers.good s.V points
      (prefix j ++ [((x.val (pos j)).val).val]).reverse) :
    ∀ j, ∃ base, (s.actualLabels h (some (indices.get j))).family.valid base ∧
      Nonempty (↥(block j) ↪ (s.actualLabels h (some (indices.get j))).family.points base) := by
  intro j
  rw [label j]
  let rejected := (Finset.range m).filter (fun z =>
    ¬ a.family.powers.good s.V points (prefix j ++ [z]).reverse)
  have occ : (s.actualLabels h (some (some ⟨(prefix j).length, short j⟩))).family.occurs
      rejected.card := s.appendBadActual h points hb (prefix j) (short j) (good j)
  obtain ⟨base, valid, ⟨emb⟩⟩ := occ
  let select : ↥(block j) ↪ ↥rejected :=
    { toFun := fun x => ⟨((x.val (pos j)).val).val,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (x.val (pos j)).val.isLt, bad j x⟩⟩
      inj' := by
        intro x y eq
        apply Subtype.ext
        funext t
        by_cases ht : t = pos j
        · subst t
          apply Subtype.ext
          apply Fin.ext
          exact congrArg Subtype.val eq
        · exact fixed j x y t ht }
  refine ⟨base, valid, ⟨?_⟩⟩
  exact (select.trans (Fintype.equivFinOfCardEq (Fintype.card_coe rejected)).toEmbedding).trans emb

#print axioms Stage.q04_realize_bad_blocks
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
