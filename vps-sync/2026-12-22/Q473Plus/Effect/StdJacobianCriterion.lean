import Q473Plus.Effect.StdLocalModel
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r t : ℕ}

def localJacobianCriterion (F : Fin t → MvPolynomial (Fin 1 × Fin r) Ω)
    (m : ℕ) : Prop :=
  ∀ u : Fin r → Ω, u ≠ 0 →
    (fun j : Fin 1 × Fin r => u j.2) ∈ zeroLocus Ω (Ideal.span (Set.range F)).radical →
    ∃ (rows : Fin m → Fin t) (cols : Fin m → Fin r),
      (Matrix.of fun i j => aeval (fun z : Fin 1 × Fin r => u z.2)
        (pderiv (0,cols j) (F (rows i)))).det ≠ 0 ∧
      ∀ i, ∃ s : MvPolynomial (Fin r) Ω, eval u s ≠ 0 ∧
        s * MvPolynomial.rename Prod.snd (F i) ∈
          Ideal.span (Set.range fun j => MvPolynomial.rename Prod.snd (F (rows j)))

theorem stdLocalSmooth_criterion {R k : Type} [Field k] [Algebra k Ω] [IsAlgClosed Ω]
    {p : ℕ} (ref : HermannBound Ω) (c : R → k) (one : R) (hc : c one = 1)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) (m : ℕ) (x : Fin p → Ω) :
    holds c (stdLocalSmooth one g m) x ↔
      localJacobianCriterion (fun i => (g i).poly (familyCoeff c x)) m := by
  rw [stdLocalSmooth_spec ref c one hc,localJacobianCriterion]
  simp only [coneQuery_spec]
  rfl
end Q473Plus.Effect.Atlas.Query

