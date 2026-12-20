import Q473Plus.Effect.LefschetzWitness
namespace Q473Plus.Effect.Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {c m n : ℕ}
  (model : Query K (Fin c)) (target : Query K (Fin n ⊕ Fin c))
  (source : Query K (Fin m ⊕ Fin c))
  (graph : Query K (Fin m ⊕ Fin n ⊕ Fin c))

def commonImage : Query K (Fin c) :=
  .both model (.both (.some n target)
    (.all n (.imp target (.some m (.both
      (source.rename (Sum.map id Sum.inr)) graph)))))

def coversPatch (z : Fin c → Ω) : Prop :=
  holds id model z ∧ (∃ y, holds id target (Sum.elim y z)) ∧
  ∀ y, holds id target (Sum.elim y z) →
    ∃ x, holds id source (Sum.elim x z) ∧ holds id graph (Sum.elim x (Sum.elim y z))

theorem commonImage_spec (z : Fin c → Ω) :
    holds id (commonImage model target source graph) z ↔
      coversPatch model target source graph z := by
  simp only [commonImage, coversPatch, holds, holds_rename]
  have eq (x : Fin m → Ω) (y : Fin n → Ω) :
      (Sum.elim x (Sum.elim y z)) ∘ Sum.map id Sum.inr = Sum.elim x z := by
    funext i
    cases i <;> rfl
  simp only [eq]

theorem descendImage [NumberField K] [IsAlgClosed Ω] (z : Fin c → Ω)
    (hz : coversPatch model target source graph z) :
    ∃ L : IntermediateField K (AlgebraicClosure K), NumberField L ∧
      FiniteDimensional K L ∧ (∃ α : L, IntermediateField.adjoin K {α} = ⊤) ∧
      ∃ a : Fin c → L, coversPatch model target source graph
        (fun i => (a i : AlgebraicClosure K)) := by
  obtain ⟨L,h,fin,prim,a,ok⟩ := Degree.lefschetz_witness _ z
    ((commonImage_spec model target source graph z).mpr hz)
  exact ⟨L,h,fin,prim,a,(commonImage_spec model target source graph _).mp ok⟩
#print axioms descendImage
end Q473Plus.Effect.Atlas.Query
