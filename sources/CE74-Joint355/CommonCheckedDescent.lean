import SearchParams
import CommonTotal
namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query Payload
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  [IsAlgClosed Ω] {c m n : ℕ}
  (model : Query K (Fin c)) (target valid : Query K (Fin n ⊕ Fin c))
  (source : Query K (Fin m ⊕ Fin c))
  (graph : Query K (Fin m ⊕ Fin n ⊕ Fin c))

theorem descendChecked (z : Fin c → Ω)
    (h : coversPatch model target source graph z) (g : mapsToTarget valid source graph z) :
    ∃ L : IntermediateField K (AlgebraicClosure K), ∃ _nf : NumberField L,
      FiniteDimensional K L ∧ (∃ β : L, IntermediateField.adjoin K {β} = ⊤) ∧
      ∃ a : Fin c → L,
        Query.holds id model (fun i => (a i : AlgebraicClosure K)) ∧
        ∀ [DecidableEq L] (α : L) (field : Coeff) (rep : Payload.Represents field α),
          fieldDecision decideAtlas α field rep
            (closeParams a (regularGraph model target valid source graph)) = true := by
  obtain ⟨L,nf,fin,prim,a,cov,total⟩ := descendRegular model target valid source graph z h g
  refine ⟨L,nf,fin,prim,a,cov.1,?_⟩
  intro dec α f rep
  apply (closeParams_spec (Ω := AlgebraicClosure K) α f rep a _).mpr
  exact (regularGraph_spec model target valid source graph _).mpr ⟨cov,total⟩
#print axioms descendChecked
end Q473Plus.Effect.FiniteProof
