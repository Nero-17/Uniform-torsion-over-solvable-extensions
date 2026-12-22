import HilbertFrameAction

namespace Q473Plus.Effect.Payload.HilbertFrameAction
open Atlas

variable {K L R H : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup H] [Module L H] {r n : ℕ}
  {c : R → K} {orbit : Query R (Fin n ⊕ Fin n)}
  {embed : (H ≃ₗ[L] (Fin r → L)) → Fin n → L}

noncomputable def rebase24 (h : HilbertFrameAction c orbit embed)
    (e : H ≃ₗ[L] (Fin r → L)) :
    HilbertFrameAction c orbit
      (fun b : (Fin r → L) ≃ₗ[L] (Fin r → L) => embed (e.trans b)) where
  I := h.I
  arity := h.arity
  cones := hilbertPush (fun v => e v) h.cones
  valid := h.valid
  encode := h.encode
  rep := by
    intro b
    rw [hilbertPush_comp]
    exact h.rep (e.trans b)
  test := h.test

#print axioms rebase24
end Q473Plus.Effect.Payload.HilbertFrameAction
