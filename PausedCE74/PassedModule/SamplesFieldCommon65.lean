import SamplesFieldQuery53
namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query
variable {R k L Ω Ψ α P : Type} [Field k] [Field L] [Field Ω] [Field Ψ]
  [Algebra k Ω] [Algebra L Ψ] {p r : ℕ}

theorem samples_field_common65 (c : R → k) (d : R → L)
    (chart : α → Query R (Fin r ⊕ Fin p)) (a : α)
    (f : Ω → Ψ) (hf : Function.Injective f)
    (x : Fin p → Ω) (v : P → Fin r → Ω) (hv : Function.Injective v)
    (hit : ∀ y, Atlas.Query.holds c (chart a) (Sum.elim (v y) x))
    (transport : ∀ y, Atlas.Query.holds c (chart a) (Sum.elim (v y) x) →
      Atlas.Query.holds d (chart a) (f ∘ Sum.elim (v y) x)) :
    ∃ (u : Fin p → Ψ) (w : P → Fin r → Ψ), Function.Injective w ∧
      (∀ y, Atlas.Query.holds d (chart a) (Sum.elim (w y) u)) ∧
      ∀ m : ℕ, (Fin m ↪ P) → chartOccurs d chart Ψ a m := by
  let w : P → Fin r → Ψ := fun y => f ∘ v y
  have inj : Function.Injective w := by
    intro i j h
    apply hv
    funext l
    exact hf (congrFun h l)
  have hh : ∀ y, Atlas.Query.holds d (chart a) (Sum.elim (w y) (f ∘ x)) := by
    intro y
    simpa only [samples_sum_elim53, w] using transport y (hit y)
  refine ⟨f ∘ x, w, inj, hh, ?_⟩
  intro m points
  exact ⟨f ∘ x, w ∘ points, inj.comp points.injective, fun i => hh (points i)⟩

theorem samples_field_actual65 (c : R → k)
    (chart : α → Query R (Fin r ⊕ Fin p)) (a : α)
    (x u : Fin p → Ω) (v w : P → Fin r → Ω)
    (hx : ∀ j, x j = u j) (hv : ∀ y j, v y j = w y j)
    (hit : ∀ y, Atlas.Query.holds c (chart a) (Sum.elim (v y) x)) :
    ∀ y, Atlas.Query.holds c (chart a) (Sum.elim (w y) u) := by
  intro y
  rw [← funext hx, ← funext (hv y)]
  exact hit y
end Q473Plus.Effect.FiniteProof
