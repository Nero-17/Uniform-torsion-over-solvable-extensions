import CommonQuotient

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry Atlas Atlas.Query

set_option synthInstance.maxSize 4500
set_option maxHeartbeats 1000000

theorem graphSource_nonempty {K : Type} [Field K] [NumberField K]
    {L : IntermediateField K (AlgebraicClosure K)} [NumberField L] {c m : ℕ}
    (F : List (Formula K (Fin m ⊕ Fin c))) (y : Fin c → L)
    (v : Fin m → AlgebraicClosure K)
    (mem : Query.holds id (vanishes F)
      (Sum.elim v (fun i => (y i : AlgebraicClosure K)))) :
    Nonempty (Spec (CommRingCat.of (affineEquations (F.map (specializeGraphParameter y))))) := by
  obtain ⟨x, span, rel⟩ := affineEquations_data (F.map (specializeGraphParameter y))
  obtain ⟨u, _⟩ := (algebra_assignment x span _ rel v).mp ((vanishes_spec y v F).mp mem)
  exact ⟨(⟨RingHom.ker u.toRingHom, RingHom.ker_isPrime u.toRingHom⟩ :
    PrimeSpectrum (affineEquations (F.map (specializeGraphParameter y))))⟩

#print axioms graphSource_nonempty
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
