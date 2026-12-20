import SearchDiv
import SearchRoot

namespace Q473Plus.Effect.FiniteProof
open Polynomial
variable {K : Type} [Field K] [IsAlgClosed K]

theorem qualified_remainder_iff (g P : Polynomial K) (hg : g ≠ 0)
    (fuel : ℕ) (enough : P.natDegree * g.natDegree ≤ fuel) :
    (∃ a : K, g.eval a = 0 ∧ P.eval a ≠ 0) ↔
      pseudoRemainder g (fuel + 1) (P ^ g.natDegree) ≠ 0 := by
  have cap : (P ^ g.natDegree).natDegree ≤ fuel := by
    rw [natDegree_pow,mul_comm]
    exact enough
  exact (qualified_root_iff g P hg).trans (not_congr (pseudoRemainder_test fuel hg cap).symm)

#print axioms qualified_remainder_iff
end Q473Plus.Effect.FiniteProof
