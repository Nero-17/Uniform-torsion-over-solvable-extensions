import HilbertSingleChart
namespace Q473Plus.Effect.Payload.HilbertSingle
variable {L G : Type} [Field L] [Fintype G] {n d : ℕ} (p : G ↪ Exp n d)

abbrev Free := G × {b : Exp n d // ¬ ∃ j, p j = b}

def pad {R : Type} [Zero R] (z : Free p → R) (i : G) (b : Exp n d) : R :=
  if h : ∃ j, p j = b then 0 else z (i,⟨b,h⟩)

noncomputable def universalRows : G → Exp n d → MvPolynomial (Free p) ℤ :=
  chartRow p (pad p MvPolynomial.X)

theorem universal_eval (z : Free p → L) (i : G) (b : Exp n d) :
    MvPolynomial.eval₂Hom (Int.castRingHom L) z (universalRows p i b) =
      chartRow p (pad p z) i b := by
  rw [universalRows, chart_specialize]
  by_cases h : ∃ j, p j = b
  · simp [chartRow, pad, h]
  · simp [chartRow, pad, h]

theorem universal_test (z : Free p → L) (h : ℕ) :
    (∀ (rows : Fin (Fintype.card (Exp n (d+1)) - h + 1) ↪ Fin n × G)
       (cols : Fin (Fintype.card (Exp n (d+1)) - h + 1) ↪ Exp n (d+1)),
       MvPolynomial.eval₂Hom (Int.castRingHom L) z
         (((equations (universalRows p)).submatrix rows cols).det) = 0) ↔
    minors (multiplication (chartRow p (pad p z))) h := by
  rw [specialize_test]
  simp only [universal_eval]

theorem free_readback (z : Free p → L) (b : Free p) :
    chartRow p (pad p z) b.1 b.2.val = z b := by
  have hn : p b.1 ≠ b.2.val := fun e => b.2.property ⟨_,e⟩
  simp [chartRow, pad, hn, b.2.property]

#print axioms universal_test
#print axioms free_readback
end Q473Plus.Effect.Payload.HilbertSingle
