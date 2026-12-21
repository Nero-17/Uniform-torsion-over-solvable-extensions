import SearchChart
import SamplesReachablePlans65

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily GeometricFamily.Ranked
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine Q473Plus.Effect.FiniteProof Atlas

theorem polarRoot244 {K : Type} [Field K] {d : Ranked K} {N : ℕ}
    (s : Stage d N) (h : s.Valid)
    {R k Ω Label : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}
    (c : R → k) (chart : Label → Query R (Fin r ⊕ Fin p)) (tag : Option (Fin N) → Label)
    (coordinates : ∀ i : Option (Fin N), ∀ b,
      (s.actualLabels h (some i)).family.valid b →
      ∃ (x : Fin p → Ω) (v : (s.actualLabels h (some i)).family.points b → Fin r → Ω),
        Function.Injective v ∧ ∀ y, Atlas.Query.holds c (chart (tag i)) (Sum.elim (v y) x)) :
    ∀ i m, (s.actualLabels h (some i)).family.occurs m → chartOccurs c chart Ω (tag i) m := by
  rintro i m ⟨b,hb,⟨q⟩⟩
  obtain ⟨x,v,inj,sat⟩ := coordinates i b hb
  exact ⟨x,fun j => v (q j),inj.comp q.injective,fun j => sat (q j)⟩

#print axioms polarRoot244
end Q473Plus.Effect.Payload
