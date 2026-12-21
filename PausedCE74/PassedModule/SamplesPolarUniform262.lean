import SamplesInverse163
import SearchLeaf19Geometric
namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Infinite Ω] [IsAlgClosed Ω] {p r s t n : ℕ}
  (q : Query K (Fin t ⊕ Fin p)) (e : (Fin r ⊕ Fin s) ≃ Fin t)
  (f : (Fin p → Ω) → (Fin r → Ω) → Fin s → Ω)
  (P : Fin n → (Fin p → Ω) → (Fin r → Ω) → Prop)

theorem polarUniform262
    (decode : ∀ (z : Fin p → Ω) (v : Fin t → Ω), holds id q (Sum.elim v z) →
      (∀ j, f z (fun a => v (e (.inl a))) j * v (e (.inr j)) = 1) ∧
      ∃ j, P j z (fun a => v (e (.inl a))))
    (finite : ∀ j z, Finite {y // P j z y}) :
    ∃ d : ℕ, ∀ z : Fin p → Ω,
      let Y := {v : Fin t → Ω // holds id q (Sum.elim v z)}
      Finite Y ∧ Nat.card Y ≤ d := by
  have hf := inverseFiniteRows163 q e f P decode finite
  obtain ⟨d,hd⟩ := uniform_finite_query q hf
  exact ⟨d,fun z => ⟨hf z,hd z⟩⟩

#print axioms polarUniform262
end Q473Plus.Effect.FiniteProof.Leaf19
