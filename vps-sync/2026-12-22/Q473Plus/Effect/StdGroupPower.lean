import Q473Plus.Effect.PointBind

namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}
    (one : R) (P : Query R (Fin r ⊕ I))
    (G : Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ I))

def groupPower : ℕ → Query R (Fin r ⊕ Fin r ⊕ I)
  | 0 => opAt G (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
      (Sum.inr ∘ Sum.inr)
  | n + 1 => somePt (normPoint one P) (Sum.inr ∘ Sum.inr) <|
      .both (rename (Sum.elim (Sum.inr ∘ Sum.inl)
        (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inr))) (groupPower n)) G

theorem groupPower_spec (c : R → k) (x : I → Ω) [AddCommGroup (normCarrier c P x)]
    (graph : ∀ a b d : normCarrier c P x,
      holds c G (Sum.elim a.val (Sum.elim b.val (Sum.elim d.val x))) ↔ a + b = d)
    (n : ℕ) (a b : normCarrier c P x) :
    holds c (groupPower one P G n) (Sum.elim a.val (Sum.elim b.val x)) ↔ n • a = b := by
  induction n generalizing b with
  | zero =>
    rw [groupPower, opAt_spec]
    refine (graph b b b).trans ?_
    rw [zero_smul]
    exact ⟨fun h => (add_left_cancel (h.trans (add_zero b).symm)).symm,
      fun h => by rw [← h, zero_add]⟩
  | succ n ih =>
    rw [groupPower, somePt_spec, succ_nsmul]
    have step (d : normCarrier c P x) :
        Sum.elim d.val (Sum.elim a.val (Sum.elim b.val x)) ∘
          Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inr)) =
        Sum.elim a.val (Sum.elim d.val x) := by
      funext i
      rcases i with i|i|i <;> rfl
    constructor
    · rintro ⟨d, hd⟩
      rw [holds, holds_rename, step d] at hd
      exact (congrArg (fun v => v + a) ((ih d).mp hd.1)).trans ((graph d a b).mp hd.2)
    · intro h
      refine ⟨n • a, ?_⟩
      rw [holds, holds_rename, step (n • a)]
      exact ⟨(ih _).mpr rfl, (graph _ a b).mpr h⟩

end Q473Plus.Effect.Atlas.Query

