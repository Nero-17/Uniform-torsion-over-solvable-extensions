import SamplesGraphBase65
import SamplesDistinctOrderedOutputs

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query
open Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

theorem chartRepeatedPool91 {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω]
    {p r m : ℕ} {c : R → k} {chart : α → Query R (Fin r ⊕ Fin p)} {a : α}
    (h : chartOccurs c chart Ω a m) {A : Type*} (f : A → Fin m) :
    ∃ (x : Fin p → Ω) (v : Fin m ↪ (Fin r → Ω)),
      (∀ b d, v (f b) = v (f d) ↔ f b = f d) ∧
      (∀ i : ℕ, Nat.card ↥(Set.range (fun u : Fin i → A => fun j => v (f (u j)))) =
        Nat.card ↥(Set.range f) ^ i) ∧
      ∀ (l i : ℕ) (u : Fin l → A) (q : Fin i → Fin l) (j : Fin i),
        holds c (chart a) (Sum.elim (v (f (u (q j)))) x) := by
  obtain ⟨x, v, sep, sat⟩ := h
  refine ⟨x, ⟨v, sep⟩, ?_, ?_, ?_⟩
  · exact fun _ _ => ⟨fun e => sep e, congrArg v⟩
  · exact fun i => distinctOrderedPointOutputs ⟨v, sep⟩ f i
  · exact fun _ _ u q j => sat (f (u (q j)))

#print axioms chartRepeatedPool91
end Q473Plus.Effect.FiniteProof
