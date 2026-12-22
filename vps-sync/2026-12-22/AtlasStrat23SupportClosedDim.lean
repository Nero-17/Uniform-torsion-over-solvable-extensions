import AtlasStrat23PositiveCut
import AtlasStrat23ClosedDim

namespace Q473Plus.Effect.FiniteProof.Strat22
open scoped TensorProduct

variable {A S : Type} [CommRing A] [CommRing S] (u : A →+* S)
    [IsDomain (A ⧸ RingHom.ker u)]

def supportClosedDrop (s : S) {E : Type} [Field E] (w : (A ⧸ RingHom.ker u) →+* E) :
    Prop :=
  let _ : Algebra (A ⧸ RingHom.ker u) S := (RingHom.kerLift u).toAlgebra
  let _ : Algebra (A ⧸ RingHom.ker u) E := w.toAlgebra
  ringKrullDim ((E ⊗[A ⧸ RingHom.ker u] S) ⧸
    Ideal.span {(1 : E) ⊗ₜ[A ⧸ RingHom.ker u] s}) <
    ringKrullDim (S ⊗[A ⧸ RingHom.ker u] FractionRing (A ⧸ RingHom.ker u))

theorem supportClosedDimAtPoint [IsDomain S] (ft : RingHom.FiniteType u)
    (s : S) (hs : s ≠ 0) :
    ∃ a : A, u a ≠ 0 ∧ ∀ (E : Type) [Field E] (v : A →+* E),
      RingHom.ker u ≤ RingHom.ker v → v a ≠ 0 →
      ∃ w : (A ⧸ RingHom.ker u) →+* E,
        w.comp (Ideal.Quotient.mk (RingHom.ker u)) = v ∧ supportClosedDrop u s w := by
  obtain ⟨a,ha,cut⟩ := supportPositiveCutAtPoint u ft s hs
  refine ⟨a,ha,?_⟩
  intro E _ v hv ne
  obtain ⟨w,hw,drop⟩ := cut E v hv ne
  refine ⟨w,hw,?_⟩
  unfold supportCutDrops at drop
  unfold supportClosedDrop
  dsimp only at drop ⊢
  rw [atlas_closed_dim] at drop
  exact drop

theorem supportClosedDimOfSurjective (s : S) {E : Type} [Field E]
    (w : (A ⧸ RingHom.ker u) →+* E) (drop : supportClosedDrop u s w)
    {T : Type} [CommRing T] :
    let _ : Algebra (A ⧸ RingHom.ker u) S := (RingHom.kerLift u).toAlgebra
    let _ : Algebra (A ⧸ RingHom.ker u) E := w.toAlgebra
    ∀ q : ((E ⊗[A ⧸ RingHom.ker u] S) ⧸
      Ideal.span {(1 : E) ⊗ₜ[A ⧸ RingHom.ker u] s}) →+* T,
      Function.Surjective q →
      ringKrullDim T < ringKrullDim (S ⊗[A ⧸ RingHom.ker u] FractionRing (A ⧸ RingHom.ker u)) := by
  intro _ _ q hq
  exact lt_of_le_of_lt (ringKrullDim_le_of_surjective q hq) drop

#print axioms supportClosedDimAtPoint
#print axioms supportClosedDimOfSurjective
end Q473Plus.Effect.FiniteProof.Strat22
