import Q473Plus.Effect.ProductZeroQuery
import Q473Plus.Effect.PrimeBound
import Q473Plus.Effect.ChartDegree
import Q473Plus.Effect.CommonField
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {K R Ω : Type} [Field Ω] [IsAlgClosed Ω] {n : ℕ}

def chartPrimeQuery (one : R) (E : List (Formula R (Fin n))) : Query R Empty :=
  productZeroQuery one (primeDegreeCap n (max 1 (Finset.univ.sup
    fun j : Fin E.length => (E.get j).bound))) E

theorem chartPrimeQuery_spec (ref : SimmonsTowsner Ω) (hn : 0 < n)
    (c : R → Ω) (one : R) (hc : c one = 1) (E : List (Formula R (Fin n)))
    (rad : (Ideal.span (Set.range fun j : Fin E.length => (E.get j).poly c)).IsRadical) :
    holds c (chartPrimeQuery one E) (Empty.elim : Empty → Ω) ↔
      (Ideal.span (Set.range fun j : Fin E.length => (E.get j).poly c)).IsPrime := by
  let d := max 1 (Finset.univ.sup fun j : Fin E.length => (E.get j).bound)
  have hg (j : Fin E.length) : ((E.get j).poly c).totalDegree ≤ d :=
    (Formula.degree_bound c _).trans ((Finset.le_sup
      (f := fun i : Fin E.length => (E.get i).bound) (Finset.mem_univ j)).trans (le_max_right _ _))
  rw [chartPrimeQuery,productZeroQuery_spec c one hc _ E rad]
  exact (prime_bound ref hn (show 0 < d from lt_of_lt_of_le (by decide : 0 < 1)
    (le_max_left _ _)) _ hg).symm

theorem chartPrimeQuery_field [Field K] [Algebra K Ω]
    (ref : SimmonsTowsner Ω) (hn : 0 < n) (E : List (Formula K (Fin n)))
    (rad : (Ideal.span (Set.range fun j : Fin E.length =>
      (E.get j).poly (algebraMap K Ω))).IsRadical) :
    holds id (chartPrimeQuery 1 E) (Empty.elim : Empty → Ω) ↔
      (Ideal.span (Set.range fun j : Fin E.length => (E.get j).poly (algebraMap K Ω))).IsPrime := by
  exact (holds_common_field id (algebraMap K Ω) (Ω := Ω)
    (fun i => by simp) _ Empty.elim).trans (chartPrimeQuery_spec ref hn _ 1 (map_one _) E rad)
end Q473Plus.Effect.Atlas.Query
