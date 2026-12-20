import CommonGraph
namespace Q473Plus.Effect.Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {c m n : ℕ}
  (model : Query K (Fin c)) (target valid : Query K (Fin n ⊕ Fin c))
  (source : Query K (Fin m ⊕ Fin c))
  (graph : Query K (Fin m ⊕ Fin n ⊕ Fin c))

def regularGraph : Query K (Fin c) :=
  .both (commonImage model target source graph)
    (.all m (.imp source (.some n (.both (valid.rename (Sum.map id Sum.inr))
      (graph.rename (fun i => match i with
        | .inl x => .inr (.inl x)
        | .inr (.inl y) => .inl y
        | .inr (.inr a) => .inr (.inr a)))))))

def mapsToTarget (z : Fin c → Ω) : Prop :=
  ∀ x, holds id source (Sum.elim x z) →
    ∃ y, holds id valid (Sum.elim y z) ∧ holds id graph (Sum.elim x (Sum.elim y z))

theorem regularGraph_spec (z : Fin c → Ω) :
    holds id (regularGraph model target valid source graph) z ↔
      coversPatch model target source graph z ∧ mapsToTarget valid source graph z := by
  change (holds id (commonImage model target source graph) z ∧ _) ↔ _
  rw [commonImage_spec]
  apply and_congr_right
  intro _
  unfold mapsToTarget
  simp only [holds,holds_rename]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  apply exists_congr
  intro y
  have hy : (Sum.elim y (Sum.elim x z)) ∘ Sum.map id Sum.inr = Sum.elim y z := by
    funext i
    cases i <;> rfl
  rw [hy]
  apply and_congr_right
  intro _
  apply iff_of_eq
  apply congrArg (holds id graph)
  funext i
  rcases i with i | i | i <;> rfl

theorem descendRegular [NumberField K] [IsAlgClosed Ω] (z : Fin c → Ω)
    (h : coversPatch model target source graph z) (g : mapsToTarget valid source graph z) :
    ∃ L : IntermediateField K (AlgebraicClosure K), NumberField L ∧
      FiniteDimensional K L ∧ (∃ α : L, IntermediateField.adjoin K {α} = ⊤) ∧
      ∃ a : Fin c → L, let y := fun i => (a i : AlgebraicClosure K)
                       coversPatch model target source graph y ∧ mapsToTarget valid source graph y := by
  obtain ⟨L,nf,fin,prim,a,ok⟩ := Degree.lefschetz_witness _ z
    ((regularGraph_spec model target valid source graph z).mpr ⟨h,g⟩)
  exact ⟨L,nf,fin,prim,a,(regularGraph_spec model target valid source graph _).mp ok⟩
#print axioms descendRegular
end Q473Plus.Effect.Atlas.Query
