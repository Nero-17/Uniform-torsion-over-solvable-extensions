import s05_r1440_rows_det
import s05_r1440_lift_det

namespace Q473.CE74.Minor1440

theorem rank_witness {p m n r : ℕ} [hp : Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hr : r ≤ (A.map (fun z => (z : ZMod p))).rank) :
    ∃ (c : Fin r ↪ Fin n) (e : Fin r ↪ Fin m),
      let M := (A.submatrix e c).map (fun z => (z : ZMod (p ^ 2)))
      let D := (A.submatrix e c).map (fun z => (z : ZMod p))
      (reduce p).mapMatrix M = D ∧ reduce p M.det = D.det ∧
        D.det ≠ 0 ∧ IsUnit M.det := by
  classical
  let B := A.map (fun z => (z : ZMod p))
  obtain ⟨b, sub, sp, li⟩ := exists_linearIndependent (ZMod p) (Set.range B.col)
  letI : Fintype b := Fintype.ofFinite b
  have hc : Fintype.card (Fin r) ≤ Fintype.card b := by
    rw [Fintype.card_fin, ← finrank_span_eq_card li, Subtype.range_coe, sp,
      ← B.rank_eq_finrank_span_cols]
    exact hr
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le hc
  have hs (i : Fin r) : ∃ k, B.col k = (t i).val := sub (t i).property
  choose k hk using hs
  have hi : Function.Injective k := by
    intro i j hij
    apply t.injective
    apply Subtype.ext
    rw [← hk i, ← hk j, hij]
  let c : Fin r ↪ Fin n := ⟨k, hi⟩
  have he : (fun i => B.col (c i)) = (fun x : b => x.val) ∘ t := funext hk
  have hli : LinearIndependent (ZMod p) (fun i => B.col (c i)) := by
    rw [he]
    exact li.comp t t.injective
  obtain ⟨e, hd⟩ := Rows1440.rows_det _ hli
  let M := (A.submatrix e c).map (fun z => (z : ZMod (p ^ 2)))
  let D := (A.submatrix e c).map (fun z => (z : ZMod p))
  have hmap : (reduce p).mapMatrix M = D := by
    ext i j
    change reduce p (A (e i) (c j) : ZMod (p ^ 2)) = (A (e i) (c j) : ZMod p)
    rw [map_intCast]
  have hn : D.det ≠ 0 := hd
  refine ⟨c, e, hmap, (reduce_det M).trans (congrArg Matrix.det hmap), hn, ?_⟩
  apply lift_det M hp.out
  rw [hmap]
  exact hn

end Q473.CE74.Minor1440
