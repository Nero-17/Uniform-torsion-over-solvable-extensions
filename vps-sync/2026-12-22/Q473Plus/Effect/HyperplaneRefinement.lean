import Q473Plus.Effect.DivisorLocal
import Q473Plus.Effect.HyperplaneQuery

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial

variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {m l r : ℕ}

theorem hyperplaneQuery_refinement [Infinite Ω] (ref : HermannBound Ω)
    (c : R → k) (one : R) (hc : c one = 1)
    (a : Fin l → Formula (R ⊕ I) (Fin r))
    (g : Fin m → Formula (R ⊕ I) (Fin r)) (q : ℕ) (x y : I → Ω)
    (pass : holds c (hyperplaneQuery one a g q) x)
    (transport : ∀ h : Fin r → Ω, h ≠ 0 → ∃ t : Fin r → Ω, t ≠ 0 ∧
      ∀ j : Fin r,
        let E := equations (familyCoeff c y) (normalizedEquations (.inl one) a j)
        let A := MvPolynomial (Fin r) Ω ⧸ E
        ∃ (ι : Type) (s : ι → A), Ideal.span (Set.range s) = ⊤ ∧
        ∃ src : ι → Fin r,
          let D := fun i => equations (familyCoeff c x)
            (normalizedEquations (.inl one) a (src i))
          ∃ φ : ∀ i, (MvPolynomial (Fin r) Ω ⧸ D i) →+* Localization.Away (s i),
            (∀ i, ((equations (familyCoeff c x) g).map (Ideal.Quotient.mk (D i))).map (φ i) =
              ((equations (familyCoeff c y) g).map (Ideal.Quotient.mk E)).map
                (algebraMap A (Localization.Away (s i)))) ∧
            (∀ i, Ideal.span {φ i (Ideal.Quotient.mk (D i) (∑ u, C (h u) * X u))} =
              Ideal.span {(algebraMap A (Localization.Away (s i))
                (Ideal.Quotient.mk E (∑ u, C (t u) * X u)))})) :
    holds c (hyperplaneQuery one a g q) y := by
  obtain ⟨h, hn, eq⟩ := (hyperplaneQuery_spec ref c one hc a g q x).mp pass
  obtain ⟨t, tn, refine_chart⟩ := transport h hn
  refine (hyperplaneQuery_spec ref c one hc a g q y).mpr ⟨t, tn, ?_⟩
  intro j
  obtain ⟨ι, s, cover, src, φ, hi, hs⟩ := refine_chart j
  let D := fun i => equations (familyCoeff c x)
    (normalizedEquations (.inl one) a (src i))
  exact divisor_common_refinement s cover (fun i => Localization.Away (s i)) φ
    (fun i => (equations (familyCoeff c x) g).map (Ideal.Quotient.mk (D i)))
    (fun i => Ideal.Quotient.mk (D i) (∑ u, C (h u) * X u))
    _ _ q (fun i => eq (src i)) hi hs

end Q473Plus.Effect.Atlas.Query

