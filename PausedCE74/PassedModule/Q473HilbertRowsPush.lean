import Q473HilbertRowsMatrix
import HilbertFrameTransport

namespace Q473Plus.Effect.Payload.HilbertSingle
variable {I K L G : Type} [Field K] [Field L] [Algebra K L]
    {n d : ℕ} [Fintype G] {arity : I → Type}

theorem chartRows_push_inverse473 (S : ∀ i, Set (arity i → Fin n → L))
    (A B : Matrix (Fin n) (Fin n) L) (ab : A * B = 1) (ba : B * A = 1)
    (i : I) (y : arity i → Fin n → L) :
    y ∈ hilbertPush A.mulVec S i ↔ B.mulVec ∘ y ∈ S i := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have e : B.mulVec ∘ (A.mulVec ∘ x) = x := by
      funext j
      simp only [Function.comp_apply, Matrix.mulVec_mulVec, ba, Matrix.one_mulVec]
    exact e.symm ▸ hx
  · intro h
    refine ⟨B.mulVec ∘ y, h, ?_⟩
    funext j
    simp only [Function.comp_apply, Matrix.mulVec_mulVec, ab, Matrix.one_mulVec]

theorem chartRows_push_test473 [DecidableEq L] (S : ∀ i, Set (arity i → Fin n → L))
    (A B : Matrix (Fin n) (Fin n) L) (ab : A * B = 1) (ba : B * A = 1)
    (i : I) (slot : arity i) (p : G ↪ Exp n d) (z : Free p → K)
    (rest : (arity i → Fin n → L) → Prop)
    (rows : ∀ x, x ∈ S i ↔ rest x ∧ x slot ∈ chartRowsLocus473 p z)
    (y : arity i → Fin n → L) :
    y ∈ hilbertPush A.mulVec S i ↔ rest (B.mulVec ∘ y) ∧
      (Finset.univ : Finset G).filter (fun j =>
        (∑ e, algebraMap K L (chartRow p (pad p z) j e) *
          monomial (B.mulVec (y slot)) e) ≠ 0) = ∅ := by
  rw [chartRows_push_inverse473 S A B ab ba, rows]
  exact and_congr Iff.rfl (chartRows_eval_all473 p z (B.mulVec (y slot)))

end Q473Plus.Effect.Payload.HilbertSingle
