import Q473Plus.Effect.FibreEquations

namespace Q473Plus.Effect.Degree
open Polynomial

theorem open_base_change {K k : Type} [Field K] [Field k] (i : K →+* k) (J : Type) (e : ℕ) :
    MvPolynomial.map i (separableOpen K J e) = separableOpen k J e := by
  unfold separableOpen
  rw [← resultant_map_map, ← derivative_map]
  have hm : (universalMonic K J e).map (MvPolynomial.map i) = universalMonic k J e := by
    unfold universalMonic
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_vectorPoly]
    simp [Function.comp_def]
  rw [hm]

end Q473Plus.Effect.Degree
