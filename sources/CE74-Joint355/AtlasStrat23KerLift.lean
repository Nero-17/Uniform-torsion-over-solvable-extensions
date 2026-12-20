import AtlasStrat23FiniteType

namespace Q473Plus.Effect.FiniteProof.Strat22

variable {A S : Type} [CommRing A] [CommRing S] (u : A →+* S)

theorem supportFiniteType (ft : RingHom.FiniteType u) :
    RingHom.FiniteType (RingHom.kerLift u) ∧ Function.Injective (RingHom.kerLift u) := by
  refine ⟨?_, RingHom.kerLift_injective u⟩
  apply RingHom.FiniteType.of_comp_finiteType (f := Ideal.Quotient.mk (RingHom.ker u))
  have eq : (RingHom.kerLift u).comp (Ideal.Quotient.mk (RingHom.ker u)) = u :=
    RingHom.ext fun a => RingHom.kerLift_mk u a
  rw [eq]
  exact ft

theorem supportDomain [IsDomain S] : IsDomain (A ⧸ RingHom.ker u) := by
  haveI : (RingHom.ker u).IsPrime := RingHom.ker_isPrime u
  infer_instance

theorem supportRepresentative (s : A ⧸ RingHom.ker u) (hs : s ≠ 0) :
    ∃ a : A, Ideal.Quotient.mk (RingHom.ker u) a = s ∧ u a ≠ 0 := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective s
  refine ⟨a,ha,fun h => hs ?_⟩
  apply RingHom.kerLift_injective u
  rw [← ha,RingHom.kerLift_mk,h,map_zero]

theorem chartSupportFiniteType {K B T : Type} [Field K] [Finite B] [Finite T]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K) :
    RingHom.FiniteType (RingHom.kerLift (chartBaseMap E g).toRingHom) ∧
      Function.Injective (RingHom.kerLift (chartBaseMap E g).toRingHom) :=
  supportFiniteType _ (chart_finite_type E g)

#print axioms chartSupportFiniteType
#print axioms supportDomain
#print axioms supportRepresentative
end Q473Plus.Effect.FiniteProof.Strat22
