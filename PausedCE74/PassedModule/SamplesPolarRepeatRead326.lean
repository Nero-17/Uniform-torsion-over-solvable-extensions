import SamplesPolarOpenRead324

namespace Q473Plus.Effect.Payload
open Q473Plus.Effect.FiniteProof.Leaf19 MvPolynomial

theorem polarRepeatRead326 {Ω K B I : Type} [Field K] [Field Ω] [Algebra K Ω] [Finite I]
    (E : List (MvPolynomial (B ⊕ I) K)) (g : MvPolynomial (B ⊕ I) K)
    (z : B → Ω)
    (dim : Ring.KrullDimLE 0 (MvPolynomial (Option I) Ω ⧸ Ideal.span (fibre_equations E g z))) :
    let T := {x : I → Ω // (∀ p ∈ E, aeval (Sum.elim z x) p = 0) ∧
      aeval (Sum.elim z x) g ≠ 0}
    ∃ (n : ℕ) (v : Fin n → MvPolynomial (Option I) Ω) (u : Fin n → Ω)
      (c : Fin n → Option I → Fin n → Ω) (w : T → Option I → Ω),
      (∀ x, ∀ p ∈ fibre_equations E g z, aeval (w x) p = 0) ∧
      ∀ (l : ℕ) (s : Fin l → T),
        (∀ r j, (s r).val j = ∑ i, u i * ∑ k, c i (some j) k * aeval (w (s r)) (v k)) ∧
        ∀ r t, (fun k => aeval (w (s r)) (v k)) =
          (fun k => aeval (w (s t)) (v k)) ↔ s r = s t := by
  intro T
  obtain ⟨n, v, u, c, w, hw, hr⟩ := polarOpenRead324 E g z dim
  refine ⟨n, v, u, c, w, hw, ?_⟩
  intro l s
  refine ⟨fun r => hr (s r), ?_⟩
  intro r t
  constructor
  · intro h
    apply Subtype.ext
    funext j
    rw [hr (s r) j, hr (s t) j]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun a : Ω => u i * a)
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun a : Ω => c i (some j) k * a) (congrFun h k)
  · intro h
    rw [h]

#print axioms polarRepeatRead326
end Q473Plus.Effect.Payload
