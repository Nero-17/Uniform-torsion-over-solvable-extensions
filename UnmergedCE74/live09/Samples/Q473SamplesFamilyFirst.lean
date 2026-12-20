import FiberStageAppend

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
open scoped Classical
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.family09_rank (s : Stage a n) (h : s.Valid) (i : Option (Fin n)) :
    Prod.Lex (· < ·) (· < ·) (s.actualLabels h (some i)).rank
      (s.actualLabels h none).rank :=
  (s.realizedBranch h i).property

theorem Stage.family09_first (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (xs : List ℕ) (len : xs.length = n)
    (start : a.family.powers.good s.V points [])
    (stop : ¬ a.family.powers.good s.V points xs.reverse)
    (cost : Option (Fin n) → ℕ)
    (bound : ∀ i m, (s.actualLabels h (some i)).family.occurs m → m ≤ cost i) :
    ∃! i : Fin n,
      (∀ j ≤ i.val, a.family.powers.good s.V points (xs.take j).reverse) ∧
      ¬ a.family.powers.good s.V points (xs.take (i.val + 1)).reverse ∧
      Prod.Lex (· < ·) (· < ·) (s.actualLabels h (some (some i))).rank a.rank ∧
      ((Finset.range k).filter (fun x =>
        ¬ a.family.powers.good s.V points (xs.take i.val ++ [x]).reverse)).card ≤
        cost (some i) := by
  let bad := fun j : ℕ => ¬ a.family.powers.good s.V points (xs.take j).reverse
  have ex : ∃ j, bad j := ⟨xs.length, by simpa [bad] using stop⟩
  have pos : Nat.find ex ≠ 0 := by
    intro eq
    have bf := Nat.find_spec ex
    rw [eq] at bf
    exact bf (by simpa using start)
  have le : Nat.find ex ≤ n := Nat.find_min' ex (by simpa [bad, ← len] using stop)
  let i : Fin n := ⟨Nat.find ex - 1, by omega⟩
  have next : i.val + 1 = Nat.find ex := by dsimp [i]; omega
  have before : ∀ j ≤ i.val, a.family.powers.good s.V points (xs.take j).reverse := by
    intro j hj
    exact Classical.byContradiction (Nat.find_min ex (show j < Nat.find ex by omega))
  have miss : bad (i.val + 1) := next.symm ▸ Nat.find_spec ex
  refine ⟨i, ⟨before, miss, s.family09_rank h (some i), ?_⟩, ?_⟩
  · have l : (xs.take i.val).length = i.val := by
      rw [List.length_take, len, min_eq_left i.isLt.le]
    have occ := s.appendBadActual h points hb (xs.take i.val)
      (by omega) (before _ le_rfl)
    have eq : (⟨(xs.take i.val).length, by omega⟩ : Fin n) = i := Fin.ext l
    rw [eq] at occ
    exact bound (some i) _ occ
  · intro j hj
    apply Fin.ext
    rcases lt_trichotomy j.val i.val with lt | eq | gt
    · exact (hj.2.1 (before _ lt)).elim
    · exact eq
    · exact (miss (hj.1 _ gt)).elim

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
