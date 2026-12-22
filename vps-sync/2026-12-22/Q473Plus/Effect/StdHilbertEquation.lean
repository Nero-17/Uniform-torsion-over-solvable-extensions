import Q473Plus.Effect.ChartMonomialFormula
import Q473Plus.Effect.ChartQuant

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p n : ℕ}

def stdHilbertNat (one : R) : ℕ → Formula R I
  | 0 => .sub (.coeff one) (.coeff one)
  | m + 1 => .add (stdHilbertNat one m) (.coeff one)

theorem stdHilbertNat_poly (c : R → k) (one : R) (hc : c one = 1) (m : ℕ) :
    (stdHilbertNat (I := I) one m).poly c = C (m : k) := by
  induction m with
  | zero => simp [stdHilbertNat, Formula.poly]
  | succ m ih => rw [stdHilbertNat, Formula.poly, ih, Formula.poly, hc, Nat.cast_succ, map_add]

def stdHilbertInt (one : R) : ℤ → Formula R I
  | .ofNat m => stdHilbertNat one m
  | .negSucc m => .sub (stdHilbertNat one 0) (stdHilbertNat one (m+1))

theorem stdHilbertInt_poly (c : R → k) (one : R) (hc : c one = 1) (m : ℤ) :
    (stdHilbertInt (I := I) one m).poly c = C (m : k) := by
  cases m with
  | ofNat m => simp [stdHilbertInt, stdHilbertNat_poly c one hc, Int.ofNat_eq_natCast]
  | negSucc m =>
    rw [stdHilbertInt, Formula.poly, stdHilbertNat_poly c one hc, stdHilbertNat_poly c one hc]
    simp [Int.cast_negSucc]

def stdHilbertEquation (one : R) : List (ℤ × (Fin p → ℕ)) → Formula R (Fin p)
  | [] => stdHilbertNat one 0
  | t :: ts => .add (.mul (stdHilbertInt one t.1) (chartPowerProduct one t.2))
      (stdHilbertEquation one ts)

theorem stdHilbertEquation_poly (c : R → k) (one : R) (hc : c one = 1)
    (ts : List (ℤ × (Fin p → ℕ))) :
    (stdHilbertEquation one ts).poly c =
      (ts.map fun t => C (t.1 : k) * ∏ i, X i ^ t.2 i).sum := by
  induction ts with
  | nil => simp [stdHilbertEquation, stdHilbertNat_poly c one hc]
  | cons t ts ih =>
    rw [stdHilbertEquation, Formula.poly, Formula.poly, stdHilbertInt_poly c one hc,
      chartPowerProduct_poly c one hc, ih, List.map_cons, List.sum_cons]

def stdHilbertQuery (one : R) (eqs : Fin n → List (ℤ × (Fin p → ℕ))) : Query R (Fin p) :=
  chartAll one fun i => .atom (.zero (stdHilbertEquation one (eqs i)))

theorem stdHilbertQuery_spec (c : R → k) (one : R) (hc : c one = 1)
    (eqs : Fin n → List (ℤ × (Fin p → ℕ))) (x : Fin p → Ω) :
    holds c (stdHilbertQuery one eqs) x ↔
    ∀ i, aeval x ((eqs i).map fun t => C (t.1 : k) * ∏ j, X j ^ t.2 j).sum = 0 := by
  rw [stdHilbertQuery, chartAll_spec]
  simp only [holds, Test.holds, stdHilbertEquation_poly c one hc]

end Q473Plus.Effect.Atlas.Query


