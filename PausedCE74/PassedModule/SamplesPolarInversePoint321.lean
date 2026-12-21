import SearchLeaf19Ideal

namespace Q473Plus.Effect.Payload
open Q473Plus.Effect.FiniteProof.Leaf19

theorem polarInversePoint321 {Ω K B I : Type} [Field K] [Field Ω] [Algebra K Ω]
    (E : List (MvPolynomial (B ⊕ I) K)) (g : MvPolynomial (B ⊕ I) K)
    (z : B → Ω) (x : I → Ω)
    (hx : ∀ p ∈ E, MvPolynomial.aeval (Sum.elim z x) p = 0)
    (hg : MvPolynomial.aeval (Sum.elim z x) g ≠ 0) :
    ∃! w : Option I → Ω, (∀ i, w (some i) = x i) ∧
      ∀ p ∈ fibre_equations E g z, MvPolynomial.aeval w p = 0 := by
  refine ⟨fun i => Option.elim i (MvPolynomial.aeval (Sum.elim z x) g)⁻¹ x,
    ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro p hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · rw [map_sub, map_one, map_mul, MvPolynomial.aeval_X, specialise_eval]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hg)
    · rw [specialise_eval]
      exact hx q hq
  · rintro w ⟨hw, he⟩
    have hw' : w = fun i => Option.elim i (w none) x := by
      funext i
      cases i with
      | none => rfl
      | some i => exact hw i
    have hz := he (MvPolynomial.X none * specialise z g - 1) (Set.mem_insert _ _)
    rw [map_sub, map_one, map_mul, MvPolynomial.aeval_X, sub_eq_zero] at hz
    have hs : MvPolynomial.aeval w (specialise z g) =
        MvPolynomial.aeval (Sum.elim z x) g := by
      rw [hw']
      exact specialise_eval z g x (w none)
    rw [hs] at hz
    funext i
    cases i with
    | some i => exact hw i
    | none =>
      change w none = (MvPolynomial.aeval (Sum.elim z x) g)⁻¹
      exact mul_right_cancel₀ hg (hz.trans (inv_mul_cancel₀ hg).symm)

#print axioms polarInversePoint321
end Q473Plus.Effect.Payload
