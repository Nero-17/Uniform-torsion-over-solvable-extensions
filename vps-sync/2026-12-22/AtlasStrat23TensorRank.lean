import AtlasStrat23SupportClosedDim
import AtlasStrat23TensorCut

namespace Q473Plus.Effect.FiniteProof.Strat22
open scoped TensorProduct
variable {A S : Type} [CommRing A] [CommRing S] (u : A →+* S)

noncomputable def supportGenericDim [IsDomain (A ⧸ RingHom.ker u)] :=
  let _ : Algebra (A ⧸ RingHom.ker u) S := (RingHom.kerLift u).toAlgebra
  ringKrullDim (S ⊗[A ⧸ RingHom.ker u] FractionRing (A ⧸ RingHom.ker u))

theorem supportTensorRank [IsDomain (A ⧸ RingHom.ker u)] (s : S)
    {E σ : Type} [Field E] (w : (A ⧸ RingHom.ker u) →+* E)
    (drop : supportClosedDrop u s w)
    (I : Ideal (MvPolynomial σ E)) (f : S →+* (MvPolynomial σ E ⧸ I))
    (compat : ∀ a : A ⧸ RingHom.ker u, f (RingHom.kerLift u a) =
      algebraMap E (MvPolynomial σ E ⧸ I) (w a))
    (vars : ∀ i : σ, ∃ b : S, f b = Ideal.Quotient.mk I (MvPolynomial.X i))
    (cut : f s = 0) :
    ringKrullDim (MvPolynomial σ E ⧸ I) < supportGenericDim u := by
  let _ : Algebra (A ⧸ RingHom.ker u) S := (RingHom.kerLift u).toAlgebra
  let _ : Algebra (A ⧸ RingHom.ker u) E := w.toAlgebra
  obtain ⟨q,hq⟩ := Leaf19.fibreTensorCut (A := A ⧸ RingHom.ker u) I f compat vars s cut
  exact supportClosedDimOfSurjective u s w drop q hq

theorem supportTensorRankAtPoint [IsDomain S] [IsDomain (A ⧸ RingHom.ker u)]
    (ft : RingHom.FiniteType u) (s : S) (hs : s ≠ 0) :
    ∃ a : A, u a ≠ 0 ∧ ∀ (E σ : Type) [Field E] (v : A →+* E),
      RingHom.ker u ≤ RingHom.ker v → v a ≠ 0 →
      ∀ (I : Ideal (MvPolynomial σ E)) (f : S →+* (MvPolynomial σ E ⧸ I)),
      (∀ b : A, f (u b) = algebraMap E (MvPolynomial σ E ⧸ I) (v b)) →
      (∀ i : σ, ∃ b : S, f b = Ideal.Quotient.mk I (MvPolynomial.X i)) →
      f s = 0 → ringKrullDim (MvPolynomial σ E ⧸ I) < supportGenericDim u := by
  obtain ⟨a,ha,bd⟩ := supportClosedDimAtPoint u ft s hs
  refine ⟨a,ha,?_⟩
  intro E σ _ v hv ne I f compat vars cut
  obtain ⟨w,hw,drop⟩ := bd E v hv ne
  refine supportTensorRank u s w drop I f ?_ vars cut
  intro b
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [RingHom.kerLift_mk,compat]
  exact congrArg (algebraMap E (MvPolynomial σ E ⧸ I)) (DFunLike.congr_fun hw c).symm

#print axioms supportTensorRank
#print axioms supportTensorRankAtPoint
end Q473Plus.Effect.FiniteProof.Strat22
