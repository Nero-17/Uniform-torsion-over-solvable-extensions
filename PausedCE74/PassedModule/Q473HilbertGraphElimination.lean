import Q473HilbertBranchIdealTest
namespace Q473Plus.Effect.Payload
open MvPolynomial
variable {K J : Type} [Field K] {d : ℕ}
    (ι : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d ⊕ J) K)
    (r : MvPolynomial (Fin d ⊕ J) K →ₐ[K] MvPolynomial (Fin d) K)
    (v : J → MvPolynomial (Fin d) K)

theorem hilbertGraphEquation473
    (h : r.comp ι = AlgHom.id K (MvPolynomial (Fin d) K))
    (hv : ∀ j, r (X (Sum.inr j)) = v j) (j : J) : r (X (Sum.inr j) - ι (v j)) = 0 := by
  have hi : r (ι (v j)) = v j := DFunLike.congr_fun h (v j)
  rw [map_sub, hv j, hi, sub_self]

end Q473Plus.Effect.Payload
