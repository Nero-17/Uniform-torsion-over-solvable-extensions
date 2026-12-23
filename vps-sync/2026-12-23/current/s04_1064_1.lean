import CommonGenerated
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query Payload
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4200

theorem transfer1064 {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {c m b : ℕ}
    (model sections : Query K (Fin c)) (z : Fin c → Ω)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (P : List (Formula K (Fin m))) (f : Formula K (Fin (m+c)))
    (G : Fin b → Formula K (Fin (m+1) ⊕ Fin c))
    (hmodel : Query.holds id model z) (hsec : Query.holds id sections z)
    (hne : ∃ y, Query.holds id (basicPatch E w) (Sum.elim y z))
    (pre : ∀ y, Query.holds id (basicPatch E w) (Sum.elim y z) →
      ∃ x, Query.holds id (vanishes (sourceParamTable P f)) (Sum.elim x z) ∧
        Query.holds id (graphEqs G) (Sum.elim x (Sum.elim y z)))
    (total : mapsToTarget (vanishes E) (vanishes (sourceParamTable P f)) (graphEqs G) z) :
    ∃ L : IntermediateField K (AlgebraicClosure K), ∃ _nf : NumberField L,
      FiniteDimensional K L ∧ (∃ β : L, IntermediateField.adjoin K {β} = ⊤) ∧
      ∃ a : Fin c → L,
        let u := fun i => (a i : AlgebraicClosure K)
        let D := fun x : Fin (m+1) → AlgebraicClosure K =>
          Query.holds id (vanishes (sourceParamTable P f)) (Sum.elim x u)
        let φ := fun (x : Fin (m+1) → AlgebraicClosure K) (i : Fin b) =>
          chartExpression x (specializeGraphParameter a (G i))
        Query.holds id model u ∧ Query.holds id sections u ∧
        (∃ x, D x) ∧ (∃ y, Query.holds id (basicPatch E w) (Sum.elim y u)) ∧
        (∀ y, Query.holds id (basicPatch E w) (Sum.elim y u) → ∃ x, D x ∧ φ x = y) ∧
        (∀ x, D x → Query.holds id (vanishes E) (Sum.elim (φ x) u)) ∧
        (∀ [DecidableEq L] (α : L) (field : Coeff) (rep : Payload.Represents field α),
          fieldDecision decideAtlas α field rep
            (closeParams a (regularGraph (.both model sections) (basicPatch E w) (vanishes E)
              (vanishes (sourceParamTable P f)) (graphEqs G))) = true) ∧
        (∀ compute : List (Formula L (Fin b)) → Set (Fin b → AlgebraicClosure K),
          ∃ O : Set (Fin (m+1) → AlgebraicClosure K), ∀ x,
            x ∈ O ↔ D x ∧ φ x ∉ compute (E.map (specializeGraphParameter a))) := by
  let joint : Query K (Fin c) := .both model sections
  obtain ⟨L,nf,fin,prim,a,cov,tt⟩ := descendRegular joint (basicPatch E w) (vanishes E)
    (vanishes (sourceParamTable P f)) (graphEqs G) z ⟨⟨hmodel,hsec⟩,hne,pre⟩ total
  refine ⟨L,nf,fin,prim,a,?_⟩
  intro u D φ
  have pair : Query.holds id model u ∧ Query.holds id sections u := cov.1
  obtain ⟨y,hy⟩ := cov.2.1
  obtain ⟨x,hx,_⟩ := cov.2.2 y hy
  refine ⟨pair.1,pair.2,⟨x,hx⟩,cov.2.1,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨s,hs,hg⟩ := cov.2.2 t ht
    exact ⟨s,hs,funext ((graphEqs_spec a s t G).mp hg)⟩
  · intro s hs
    obtain ⟨t,ht,hg⟩ := tt s hs
    have eq : φ s = t := funext ((graphEqs_spec a s t G).mp hg)
    rw [eq]
    exact ht
  · intro dec α field rep
    apply (closeParams_spec (Ω := AlgebraicClosure K) α field rep a _).mpr
    exact (regularGraph_spec joint (basicPatch E w) (vanishes E)
      (vanishes (sourceParamTable P f)) (graphEqs G) u).mpr ⟨cov,tt⟩
  · intro compute
    exact ⟨{x | D x ∧ φ x ∉ compute (E.map (specializeGraphParameter a))}, fun _ => Iff.rfl⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
#print axioms Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.transfer1064