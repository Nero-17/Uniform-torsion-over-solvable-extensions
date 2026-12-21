import Q04
import SamplesRankPointsInduction

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.subpool_maximal_prefix_T09 {K : Type} [Field K] {a : Ranked K}
    {n m : ℕ} (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B}
    (points : Fin m ↪ a.family.points b) (hb : a.family.valid b)
    (pool : Finset (Fin m))
    (terminal : ∀ xs : List ↥pool, xs.length = n →
      ¬ a.family.powers.good s.V points (xs.map (fun x => x.val.val)).reverse)
    (M : Option (Fin n) → ℕ)
    (bounded : ∀ e d, (s.actualLabels h (some e)).family.occurs d → d ≤ M e)
    (l : ℕ) :
    Fintype.card (Fin l → ↥pool) ≤ (Finset.univ.sup M) ^ l := by
  classical
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  apply Nat.pow_le_pow_left
  by_cases initial : a.family.powers.good s.V points ([] : List ℕ).reverse
  case neg =>
    obtain ⟨_, occ⟩ := s.emptyPrefix_actualBase h hb points initial
    have small : pool.card ≤ m := by simpa using Finset.card_le_univ pool
    exact small.trans ((bounded none m occ).trans
      (Finset.le_sup (f := M) (Finset.mem_univ none)))
  let encode := fun x : ↥pool => x.val.val
  let lengths := (Finset.range (n + 1)).filter fun k =>
    ∃ xs : List ↥pool, xs.length = k ∧
      a.family.powers.good s.V points (xs.map encode).reverse
  have nonempty : lengths.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), [], rfl, initial⟩⟩
  obtain ⟨inRange, xs, size, good⟩ :=
    Finset.mem_filter.mp (Finset.max'_mem lengths nonempty)
  have le : xs.length ≤ n := by
    rw [size]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp inRange)
  have lt : xs.length < n :=
    lt_of_le_of_ne le (fun eq => terminal xs eq good)
  let w := xs.map encode
  have short : w.length < n := by simpa [w] using lt
  have bad (x : ↥pool) :
      ¬ a.family.powers.good s.V points (w ++ [x.val.val]).reverse := by
    intro extended
    have mem : xs.length + 1 ∈ lengths := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ lt),
        xs ++ [x], by simp, ?_⟩
      simpa only [List.map_append, List.map_cons, List.map_nil, w, encode] using extended
    have impossible := Finset.le_max' lengths _ mem
    rw [← size] at impossible
    exact (Nat.not_succ_le_self _) impossible
  let e : Option (Fin n) := some ⟨w.length, short⟩
  let indices := [e]
  let block : Fin indices.length → Finset (Fin 1 → ↥pool) := fun _ => Finset.univ
  have realized := s.q04_realize_bad_blocks h points hb pool indices block
    (fun _ => w) (fun _ => short)
    (by
      intro j
      have hj : j = (0 : Fin indices.length) := by
        apply Fin.ext
        have hjlt := j.isLt
        change j.val < 1 at hjlt
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hjlt)
      subst j
      rfl)
    (fun _ => good) (fun _ => 0)
    (fun _ _ _ t ht => False.elim (ht (Subsingleton.elim t 0)))
    (fun _ x => bad (x.val 0))
  obtain ⟨base, valid, ⟨emb⟩⟩ := realized 0
  let single : ↥pool ↪ ↥(block 0) :=
    { toFun := fun x => ⟨fun _ => x, Finset.mem_univ _⟩
      inj' := by
        intro x y eq
        exact congrArg (fun z : ↥(block 0) => z.val 0) eq }
  have one : pool.card ≤ M e := by
    apply bounded e
    exact ⟨base, valid, ⟨
      (Fintype.equivFinOfCardEq (Fintype.card_coe pool)).symm.toEmbedding.trans
        (single.trans emb)⟩⟩
  exact one.trans (Finset.le_sup (f := M) (Finset.mem_univ e))

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

