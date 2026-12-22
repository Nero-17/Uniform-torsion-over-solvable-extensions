import Mathlib

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial

theorem word_homogeneous {Ω : Type*} [Field Ω] {d r : ℕ}
    (v : (Fin d → Fin r) → Ω) :
    (∑ w : Fin d → Fin r, C (v w) * ∏ i, X (w i)).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro w _
  apply IsHomogeneous.C_mul
  simpa using IsHomogeneous.prod Finset.univ (fun i : Fin d => X (R := Ω) (w i))
    (fun _ => 1) (fun i _ => isHomogeneous_X Ω (w i))

end Q473Plus.Effect.Atlas.Query

