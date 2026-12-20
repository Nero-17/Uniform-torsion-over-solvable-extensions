import CommonCheckedDescent

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query Payload

theorem descendTwoGraphs1064 {K Ω : Type} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {c m n p q : ℕ}
    (model sections : Query K (Fin c))
    (target valid : Query K (Fin n ⊕ Fin c))
    (source : Query K (Fin m ⊕ Fin c))
    (graph : Query K (Fin m ⊕ Fin n ⊕ Fin c))
    (patch rangeTest : Query K (Fin q ⊕ Fin c))
    (domain : Query K (Fin p ⊕ Fin c))
    (fractions : Query K (Fin p ⊕ Fin q ⊕ Fin c))
    (z : Fin c → Ω)
    (h : coversPatch model target source graph z)
    (g : mapsToTarget valid source graph z)
    (s : coversPatch sections patch domain fractions z)
    (t : mapsToTarget rangeTest domain fractions z) :
    ∃ L : IntermediateField K (AlgebraicClosure K), ∃ _nf : NumberField L,
      FiniteDimensional K L ∧ (∃ β : L, IntermediateField.adjoin K {β} = ⊤) ∧
      ∃ a : Fin c → L,
        Query.holds id model (fun i => (a i : AlgebraicClosure K)) ∧
        Query.holds id sections (fun i => (a i : AlgebraicClosure K)) ∧
        ∀ [DecidableEq L] (α : L) (field : Coeff) (rep : Payload.Represents field α),
          fieldDecision decideAtlas α field rep
            (closeParams a (regularGraph model target valid source graph)) = true ∧
          fieldDecision decideAtlas α field rep
            (closeParams a (regularGraph sections patch rangeTest domain fractions)) = true := by
  let joint : Query K (Fin c) :=
    .both model (regularGraph sections patch rangeTest domain fractions)
  have hj : coversPatch joint target source graph z :=
    ⟨⟨h.1, (regularGraph_spec sections patch rangeTest domain fractions z).mpr ⟨s,t⟩⟩, h.2⟩
  obtain ⟨L,nf,fin,prim,a,cov,total⟩ :=
    descendRegular joint target valid source graph z hj g
  have paired : Query.holds id model (fun i => (a i : AlgebraicClosure K)) ∧
      Query.holds id (regularGraph sections patch rangeTest domain fractions)
        (fun i => (a i : AlgebraicClosure K)) := cov.1
  have second := (regularGraph_spec sections patch rangeTest domain fractions _).mp paired.2
  refine ⟨L,nf,fin,prim,a,paired.1,second.1.1,?_⟩
  intro dec α f rep
  constructor
  · apply (closeParams_spec (Ω := AlgebraicClosure K) α f rep a _).mpr
    exact (regularGraph_spec model target valid source graph _).mpr
      ⟨⟨paired.1,cov.2⟩,total⟩
  · exact (closeParams_spec (Ω := AlgebraicClosure K) α f rep a _).mpr paired.2

#print axioms descendTwoGraphs1064
end Q473Plus.Effect.FiniteProof
