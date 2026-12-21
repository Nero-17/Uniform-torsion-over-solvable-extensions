import SamplesPolarRead265
import SamplesPolarRoot244

namespace Q473Plus.Effect.Payload
open Atlas CategoryTheory AlgebraicGeometry GeometricFamily GeometricFamily.Ranked
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine Q473Plus.Effect.FiniteProof

theorem polarRecovered266 {K M Label : Type} [Field K] [Field M] [Algebra K M]
    {d : Ranked K} {N p r a t n : ℕ} (s : Stage d N) (h : s.Valid)
    (chart : Label → Query K (Fin t ⊕ Fin p)) (tag : Option (Fin N) → Label)
    (e : (Fin r ⊕ Fin a) ≃ Fin t)
    (den : Option (Fin N) → (Fin p → M) → (Fin r → M) → Fin a → M)
    (P : Option (Fin N) → Fin n → (Fin p → M) → (Fin r → M) → Prop)
    (encode : ∀ i (z : Fin p → M) (v : Fin t → M),
      (∀ j, den i z (fun y => v (e (.inl y))) j * v (e (.inr j)) = 1) →
      (∃ j, P i j z (fun y => v (e (.inl y)))) →
      Atlas.Query.holds (id : K → K) (chart (tag i)) (Sum.elim v z))
    (raw : ∀ i : Option (Fin N), ∀ b, (s.actualLabels h (some i)).family.valid b →
      ∃ (z : Fin p → M) (y : (s.actualLabels h (some i)).family.points b → Fin r → M)
        (read : (Fin r → M) → Option ((s.actualLabels h (some i)).family.points b)),
        (∀ x, read (y x) = Option.some x) ∧ (∀ x, ∃ j, P i j z (y x)) ∧ ∀ x j, den i z (y x) j ≠ 0) :
    ∀ i : Option (Fin N), ∀ b, (s.actualLabels h (some i)).family.valid b →
      ∃ (z : Fin p → M) (v : (s.actualLabels h (some i)).family.points b → Fin t → M),
        Function.Injective v ∧ ∀ x, Atlas.Query.holds (id : K → K) (chart (tag i)) (Sum.elim (v x) z) := by
  intro i b hb
  obtain ⟨z,y,read,recover,mem,nz⟩ := raw i b hb
  exact Leaf19.inversePointRows163 (chart (tag i)) e (den i) (P i) (encode i) z y (polarRead265 y read recover) mem nz

#print axioms polarRecovered266
end Q473Plus.Effect.Payload
