import Mathlib

namespace Q473.CE74.Rows1440

theorem rows_det {p m r : ℕ} [Fact p.Prime]
    (v : Fin r → Fin m → ZMod p) (hv : LinearIndependent (ZMod p) v) :
    ∃ e : Fin r ↪ Fin m, (Matrix.of (fun i j => v j (e i))).det ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin r) (ZMod p) := Matrix.of fun i j => v j i
  have hcol : LinearIndependent (ZMod p) A.col := hv
  have hr : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range A.row)) = r := by
    rw [← A.rank_eq_finrank_span_row, A.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcol, Fintype.card_fin]
  obtain ⟨b, sub, sp, li⟩ := exists_linearIndependent (ZMod p) (Set.range A.row)
  letI : Fintype b := Fintype.ofFinite b
  have hc : Fintype.card b = r := by
    rw [← finrank_span_eq_card li, Subtype.range_coe, sp, hr]
  let t : Fin r ≃ b := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hc])
  have hs (i : Fin r) : ∃ k, A.row k = (t i).val := sub (t i).property
  choose k hk using hs
  have hi : Function.Injective k := by
    intro i j hij
    apply t.injective
    apply Subtype.ext
    rw [← hk i, ← hk j, hij]
  let B : Matrix (Fin r) (Fin r) (ZMod p) := Matrix.of fun i j => v j (k i)
  have he : B.row = (fun x : b => x.val) ∘ t := funext hk
  have hB : LinearIndependent (ZMod p) B.row := by
    rw [he]
    exact li.comp t t.injective
  refine ⟨⟨k, hi⟩, ?_⟩
  change B.det ≠ 0
  exact (Matrix.isUnit_iff_isUnit_det B |>.mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hB)).ne_zero

end Q473.CE74.Rows1440
