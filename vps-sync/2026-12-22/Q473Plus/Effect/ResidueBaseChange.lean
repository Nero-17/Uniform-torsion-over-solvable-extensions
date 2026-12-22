import Q473Plus.Effect.UniversalResidue
namespace Q473Plus.Effect.Degree
open Polynomial
variable {K k J : Type} [Field K] [Field k]

set_option maxHeartbeats 1000000 in
theorem universalResidue_baseChange (i : K →+* k) (e : ℕ) (F : MvPolynomial J K) :
    (universalResidue e F).map (MvPolynomial.map i) =
      universalResidue e (MvPolynomial.map i F) := by
  have hm : (universalMonic K J e).map (MvPolynomial.map i) = universalMonic k J e := by
    simp [universalMonic,map_vectorPoly]
  rw [universalResidue,universalResidue,map_modByMonic _ universalMonic_monic,hm]
  apply congrArg (fun f => f %ₘ universalMonic k J e)
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.map_C,MvPolynomial.aeval_C]
    change (C (MvPolynomial.C a)).map (MvPolynomial.map i) = C (MvPolynomial.C (i a))
    simp
  | add a b ha hb => simp only [map_add,Polynomial.map_add,ha,hb]
  | mul_X a j ha =>
    simp only [map_mul,Polynomial.map_mul,MvPolynomial.map_X,MvPolynomial.aeval_X,ha]
    simp [universalCoordinates,map_vectorPoly]
end Q473Plus.Effect.Degree


