import SearchChart
namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query
variable {R k L Ω Ψ α : Type} [Field k] [Field L] [Field Ω] [Field Ψ]
  [Algebra k Ω] [Algebra L Ψ] {p r m : ℕ}

theorem samples_sum_elim53 (f : Ω → Ψ) (v : Fin r → Ω) (x : Fin p → Ω) :
    f ∘ Sum.elim v x = Sum.elim (f ∘ v) (f ∘ x) := by
  funext j
  cases j <;> rfl

theorem samples_field_query53 (c : R → k) (d : R → L)
    (chart : α → Query R (Fin r ⊕ Fin p)) (a : α)
    (f : Ω → Ψ) (hf : Function.Injective f)
    (transfer : ∀ w : Fin r ⊕ Fin p → Ω, Atlas.Query.holds c (chart a) w →
      Atlas.Query.holds d (chart a) (f ∘ w))
    (occ : chartOccurs c chart Ω a m) : chartOccurs d chart Ψ a m := by
  obtain ⟨x,v,hv,hh⟩ := occ
  refine ⟨f ∘ x, fun i => f ∘ v i, ?_, ?_⟩
  · intro i j eq
    apply hv
    funext l
    exact hf (congrFun eq l)
  · intro i
    change Atlas.Query.holds d (chart a) (Sum.elim (f ∘ v i) (f ∘ x))
    rw [← samples_sum_elim53 f (v i) x]
    exact transfer _ (hh i)
end Q473Plus.Effect.FiniteProof
