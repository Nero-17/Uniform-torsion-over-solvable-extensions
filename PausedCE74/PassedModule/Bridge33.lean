import Single33
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily
open CategoryTheory Topology TopologicalSpace Strat22 Strat23Support

open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem decodedLiveNative33 {K B T : Type} [Field K]
    (es gs : List (MvPolynomial (B ⊕ T) K)) (b q : MvPolynomial (B ⊕ T) K)
    (hits : HitFibreNative17 (Strat23Support.chartFamily es gs.prod)
        (Strat23Support.chartFamily (b :: es) (q * gs.prod))
        (Strat23Support.chartFamily (b :: es) (q * gs.prod)).π
        (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Strat23Support.chartIdeal es gs.prod)
          (rename some b))).carrier) :
    finiteOpenLiveNative32 (Strat23Support.chartFamily es gs.prod)
      (Strat23Support.chartFamily (b :: es) (q :: gs).prod)
      (Strat23Support.chartFamily (b :: es) (q :: gs).prod).π := by
  rw [List.prod_cons]
  apply finiteOpenOfSingleNative32
  obtain ⟨j, ind, sq, avoid⟩ := chartInnerAvoid72 es b q gs.prod
  let U := PrimeSpectrum.basicOpen (Ideal.Quotient.mk (Strat23Support.chartIdeal es gs.prod)
    (rename some b))
  apply innerFibreLive72 es b q gs.prod j ind sq U.carrier U.isOpen (fun y => (avoid y).1)
  exact hits
#print axioms decodedLiveNative33
end Q473Plus.Effect.FiniteProof
