import Q473Plus.Effect.ChartIndependentQuery
import Q473Plus.Effect.ChartQuant
import Q473Plus.Effect.ChartSupported
import Q473Plus.Effect.ChartNormalCriterion
import Q473Plus.Effect.ChartRow
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {a p q r d : ℕ}

def firstChartCode (pick : Fin q → Fin a) : ℕ := (finFunctionFinEquiv pick).val

theorem firstChartCode_injective : Function.Injective (firstChartCode (a := a) (q := q)) :=
  fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

def chartOrder (one : R) (i j : ℕ) : Query R (Fin p) :=
  let yes : Test R (Fin p) := .zero (.sub (.coeff one) (.coeff one))
  .atom (if i ≤ j then yes else .neg yes)

theorem chartOrder_spec (c : R → k) (one : R) (i j : ℕ) (x : Fin p → Ω) :
    holds c (chartOrder one i j) x ↔ i ≤ j := by
  by_cases h : i ≤ j <;> simp [chartOrder,h,holds,Test.holds,Formula.poly]

def chartNormalQuery (one : R) (mon : Fin a → Formula R (Fin r))
    (slot : Fin a → Fin a → Fin p) (q : ℕ) : Query R (Fin p) :=
  let test := chartIndependent one (chartFormula one mon slot) mon (q := q)
  let pick := (finFunctionFinEquiv : (Fin q → Fin a) ≃ Fin (a ^ q)).symm
  chartAny one fun i : Fin (a ^ q) => .both (test (pick i))
    (.both (chartAll one fun j : Fin (a ^ q) => .imp (test (pick j))
      (chartOrder one (firstChartCode (pick i)) (firstChartCode (pick j))))
      (chartSupported one slot (pick i)))

theorem chartNormalQuery_spec (c : R → k) (one : R) (mon : Fin a → Formula R (Fin r))
    (slot : Fin a → Fin a → Fin p) (q : ℕ) (x : Fin p → Ω)
    (L : (Fin a → Ω) ≃ₗ[Ω] ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω d))
    (basis : ∀ i, MvPolynomial.rename (fun j => ((0 : Fin 1), j))
      ((mon i).poly (algebraMap k Ω ∘ c)) = (L (Pi.single i 1)).val) :
    holds c (chartNormalQuery one mon slot q) x ↔
      chartNormal (firstChartCode (q := q)) (degreeRelations L (coneIdeal c (chartFormula one mon slot) x))
        (fun i j => x (slot i j)) := by
  rw [chart_normal_criterion, and_iff_right (chart_row c one mon slot x L basis)]
  simp only [chartNormalQuery, chartAny_spec,holds,chartAll_spec,chartOrder_spec,
    chartIndependent_spec c one _ _ _ x L basis,chartSupported_spec]
  let e := (finFunctionFinEquiv : (Fin q → Fin a) ≃ Fin (a ^ q)).symm
  constructor
  · rintro ⟨i,hi,least,hs⟩
    refine ⟨e i,hi,?_,hs⟩
    intro u
    obtain ⟨j,rfl⟩ := e.surjective u
    exact least j
  · rintro ⟨u,hu,least,hs⟩
    obtain ⟨i,rfl⟩ := e.surjective u
    exact ⟨i,hu,fun j => least (e j),hs⟩
end Q473Plus.Effect.Atlas.Query

