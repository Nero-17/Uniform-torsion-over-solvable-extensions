import SamplesPolarDimTable317
import SamplesPolarInversePoint321
import SamplesPolarLinearRead323

namespace Q473Plus.Effect.Payload
open Q473Plus.Effect.FiniteProof.Leaf19 MvPolynomial

theorem polarOpenRead324 {Ω K B I : Type} [Field K] [Field Ω] [Algebra K Ω] [Finite I]
    (E : List (MvPolynomial (B ⊕ I) K)) (g : MvPolynomial (B ⊕ I) K)
    (z : B → Ω)
    (dim : Ring.KrullDimLE 0 (MvPolynomial (Option I) Ω ⧸ Ideal.span (fibre_equations E g z))) :
    let T := {x : I → Ω // (∀ p ∈ E, aeval (Sum.elim z x) p = 0) ∧
      aeval (Sum.elim z x) g ≠ 0}
    ∃ (n : ℕ) (v : Fin n → MvPolynomial (Option I) Ω) (u : Fin n → Ω)
      (c : Fin n → Option I → Fin n → Ω) (w : T → Option I → Ω),
      (∀ x, ∀ p ∈ fibre_equations E g z, aeval (w x) p = 0) ∧
      ∀ x : T, ∀ j, x.val j = ∑ i, u i * ∑ k, c i (some j) k * aeval (w x) (v k) := by
  intro T
  obtain ⟨n, v, u, c, hu, hc⟩ := polarDimTable317 (fibre_equations E g z) dim
  choose w hw using fun x : T =>
    (polarInversePoint321 E g z x.val x.property.1 x.property.2).exists
  refine ⟨n, v, u, c, w, fun x => (hw x).2, ?_⟩
  intro x j
  exact ((hw x).1 j).symm.trans
    (polarLinearRead323 (fibre_equations E g z) v u c hu hc (w x) (hw x).2 (some j))

#print axioms polarOpenRead324
end Q473Plus.Effect.Payload
