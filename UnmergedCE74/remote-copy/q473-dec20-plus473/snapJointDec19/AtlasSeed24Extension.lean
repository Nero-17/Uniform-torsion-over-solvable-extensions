import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier

namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem seed24Extension {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {X Y : Scheme.{0}} (p : X ⟶ Y) [LocallyOfFiniteType p]
    (V : X.Opens) (v : Spec (CommRingCat.of Ω) ⟶ Y)
    (h : ∃ u : X, u ∈ V ∧ p u = v (IsLocalRing.closedPoint Ω)) :
    ∃ r : Spec (CommRingCat.of Ω) ⟶ X, r ≫ p = v ∧
      r (IsLocalRing.closedPoint Ω) ∈ V := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback p v) u (IsLocalRing.closedPoint Ω) e
  have : JacobsonSpace ↥(pullback p v) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd p v)
  have live : ((pullback.fst p v) ⁻¹' (V : Set X)).Nonempty :=
    ⟨t,show pullback.fst p v t ∈ V from ht.symm ▸ hu⟩
  obtain ⟨x,hx,hclosed⟩ := nonempty_inter_closedPoints live
    (V.isOpen.preimage (pullback.fst p v).continuous).isLocallyClosed
  change IsClosed {x} at hclosed
  refine ⟨pointOfClosedPoint (pullback.snd p v) x hclosed ≫ pullback.fst p v, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition]
    exact pointOfClosedPoint_comp_assoc (pullback.snd p v) x hclosed v
  · exact (congrArg (fun z => pullback.fst p v z ∈ V)
      (pointOfClosedPoint_apply (pullback.snd p v) x hclosed (IsLocalRing.closedPoint Ω))).mpr hx

#print axioms seed24Extension
end Q473Plus.Effect.FiniteProof.Project19
