import Mathlib

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial

theorem chart_monomial_rename {Ω : Type} [Field Ω] {r : ℕ}
    (s : Fin 1 × Fin r →₀ ℕ) :
    MvPolynomial.rename (fun j => ((0 : Fin 1),j))
      (∏ j, MvPolynomial.X j ^ s (0,j) : MvPolynomial (Fin r) Ω) =
      MvPolynomial.monomial s (1 : Ω) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_prod_type]
  simp [Fin.prod_univ_one, map_prod, map_pow, rename_X]

end Q473Plus.Effect.Atlas.Query

