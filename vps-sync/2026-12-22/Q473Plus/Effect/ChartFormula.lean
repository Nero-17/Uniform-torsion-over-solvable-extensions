import Q473Plus.Effect.WordFormula

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t r p : ℕ}

def chartMonomial (m : Formula R (Fin r)) : Formula (R ⊕ Fin p) (Fin 1 × Fin r) :=
  m.recode (fun a => .coeff (.inl a)) (fun j => .var (0, j))

theorem chartMonomial_poly (c : R → k) (x : Fin p → Ω) (m : Formula R (Fin r)) :
    (chartMonomial m).poly (familyCoeff c x) =
      MvPolynomial.rename (fun j => ((0 : Fin 1), j)) (m.poly (algebraMap k Ω ∘ c)) := by
  induction m <;> simp_all [chartMonomial, Formula.recode, Formula.poly, familyCoeff]

def chartFormula (one : R) (mon : Fin t → Formula R (Fin r))
    (slot : Fin t → Fin t → Fin p) (i : Fin t) : Formula (R ⊕ Fin p) (Fin 1 × Fin r) :=
  .sub (chartMonomial (mon i)) (matrixSum (.inl one) fun j =>
    .mul (.coeff (.inr (slot i j))) (chartMonomial (mon j)))

theorem chartFormula_poly (c : R → k) (one : R) (mon : Fin t → Formula R (Fin r))
    (slot : Fin t → Fin t → Fin p) (i : Fin t) (x : Fin p → Ω) :
    (chartFormula one mon slot i).poly (familyCoeff c x) =
      MvPolynomial.rename (fun j => ((0 : Fin 1), j)) ((mon i).poly (algebraMap k Ω ∘ c)) -
        ∑ j, x (slot i j) •
          MvPolynomial.rename (fun u => ((0 : Fin 1), u)) ((mon j).poly (algebraMap k Ω ∘ c)) := by
  simp only [chartFormula, Formula.poly, matrixSum_poly, chartMonomial_poly, Algebra.smul_def] <;> rfl

end Q473Plus.Effect.Atlas.Query

