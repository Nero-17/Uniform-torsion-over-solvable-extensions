import AtlasStrat23KerLift
import Q473Plus.Effect.UniformDropField

namespace Q473Plus.Effect.FiniteProof.Strat22
open PrimeSpectrum
open scoped TensorProduct

variable {A S : Type} [CommRing A] [CommRing S] (u : A →+* S)

def supportCutDrops [IsDomain (A ⧸ RingHom.ker u)] (s : S)
    {E : Type} [Field E] (w : (A ⧸ RingHom.ker u) →+* E) : Prop :=
  let _ : Algebra (A ⧸ RingHom.ker u) S := (RingHom.kerLift u).toAlgebra
  let _ : Algebra (A ⧸ RingHom.ker u) E := w.toAlgebra
  topologicalKrullDim ↥((basicOpen ((1 : E) ⊗ₜ[A ⧸ RingHom.ker u] s) :
      Set (PrimeSpectrum (E ⊗[A ⧸ RingHom.ker u] S)))ᶜ) <
    ringKrullDim (S ⊗[A ⧸ RingHom.ker u] FractionRing (A ⧸ RingHom.ker u))

theorem supportPositiveCut [IsDomain S] [IsDomain (A ⧸ RingHom.ker u)]
    (ft : RingHom.FiniteType u) (s : S) (hs : s ≠ 0) :
    ∃ a : A, u a ≠ 0 ∧ ∀ (E : Type) [Field E] (w : (A ⧸ RingHom.ker u) →+* E),
      w (Ideal.Quotient.mk (RingHom.ker u) a) ≠ 0 → supportCutDrops u s w := by
  let _ : Algebra (A ⧸ RingHom.ker u) S := (RingHom.kerLift u).toAlgebra
  obtain ⟨finite,inj⟩ := supportFiniteType u ft
  haveI : Algebra.FiniteType (A ⧸ RingHom.ker u) S := finite
  obtain ⟨t,ht,_,drop⟩ := uniform_drop_field (A ⧸ RingHom.ker u)
    (FractionRing (A ⧸ RingHom.ker u)) S inj s hs 1 one_ne_zero
  obtain ⟨a,ha,ne⟩ := supportRepresentative u t ht
  refine ⟨a,ne,?_⟩
  intro E _ w hw
  let _ : Algebra (A ⧸ RingHom.ker u) E := w.toAlgebra
  rw [ha] at hw
  exact drop E hw

theorem supportPositiveCutAtPoint [IsDomain S] [IsDomain (A ⧸ RingHom.ker u)]
    (ft : RingHom.FiniteType u) (s : S) (hs : s ≠ 0) :
    ∃ a : A, u a ≠ 0 ∧ ∀ (E : Type) [Field E] (v : A →+* E),
      RingHom.ker u ≤ RingHom.ker v → v a ≠ 0 →
      ∃ w : (A ⧸ RingHom.ker u) →+* E,
        w.comp (Ideal.Quotient.mk (RingHom.ker u)) = v ∧ supportCutDrops u s w := by
  obtain ⟨a,ha,drop⟩ := supportPositiveCut u ft s hs
  refine ⟨a,ha,?_⟩
  intro E _ v hv ne
  let w := Ideal.Quotient.lift (RingHom.ker u) v (fun _ h => hv h)
  exact ⟨w,RingHom.ext (fun _ => rfl),drop E w ne⟩

#print axioms supportPositiveCut
#print axioms supportPositiveCutAtPoint
end Q473Plus.Effect.FiniteProof.Strat22
