import FiberStageFullPool

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
open scoped Classical

theorem Stage.firstBadPoolPositive {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (word : List ℕ) (len : word.length ≤ n) (valid : ∀ x ∈ word, x < k)
    (start : a.family.powers.good s.V points [])
    (stop : ¬ a.family.powers.good s.V points word.reverse) :
    ∃ i : ℕ, ∃ hi : i < word.length, ∃ lt : (word.take i).length < n,
      (∀ j ≤ i, a.family.powers.good s.V points (word.take j).reverse) ∧
      let bad := (Finset.range k).filter (fun x =>
        ¬ a.family.powers.good s.V points (word.take i ++ [x]).reverse)
      word[i] ∈ bad ∧ bad.Nonempty ∧ 0 < bad.card ∧
        (s.actualLabels h (some (some ⟨(word.take i).length, lt⟩))).family.occurs bad.card := by
  have failure : ∃ j, ¬ a.family.powers.good s.V points (word.take j).reverse :=
    ⟨word.length, by simpa using stop⟩
  have minle : Nat.find failure ≤ word.length :=
    Nat.find_min' failure (by simpa using stop)
  have failed := Nat.find_spec failure
  have earlier := fun j (hj : j < Nat.find failure) => not_not.mp (Nat.find_min failure hj)
  cases eq : Nat.find failure with
  | zero =>
    rw [eq] at failed
    exact False.elim (failed (by simpa using start))
  | succ i =>
    rw [eq] at minle failed
    have hi : i < word.length := minle
    have lt : (word.take i).length < n := by rw [List.length_take]; omega
    have prior : ∀ j ≤ i, a.family.powers.good s.V points (word.take j).reverse :=
      fun j hj => earlier j (by rw [eq]; omega)
    refine ⟨i, hi, lt, prior, ?_⟩
    intro bad
    have mem : word[i] ∈ bad := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (valid _ (List.getElem_mem hi)), ?_⟩
      rw [List.take_succ_eq_append_getElem hi] at failed
      exact failed
    have ne : bad.Nonempty := ⟨_, mem⟩
    exact ⟨mem, ne, Finset.card_pos.mpr ne,
      (s.fullBadPoolActual h points hb (word.take i) lt (prior i le_rfl)).2.1⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
