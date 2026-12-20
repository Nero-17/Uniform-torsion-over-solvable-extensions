import AtlasStrat23Projection

namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial

theorem chart_finite_type {K B T : Type} [Field K] [Finite B] [Finite T]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K) :
    RingHom.FiniteType (chartBaseMap E g).toRingHom := by
  classical
  letI := Fintype.ofFinite (Option (B ⊕ T))
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (MvPolynomial B K))
  have eq : (chartBaseMap E g).toRingHom.comp (algebraMap K (MvPolynomial B K)) =
      algebraMap K (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) :=
    RingHom.ext fun c => (chartBaseMap E g).commutes c
  rw [eq]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

#print axioms chart_finite_type
end Q473Plus.Effect.FiniteProof.Strat22
