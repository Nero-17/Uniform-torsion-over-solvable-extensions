import Q473Plus.Effect.LefschetzQuery
import Q473Plus.Effect.LefschetzField
namespace Q473Plus.Effect.Degree
open Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {n : ℕ}

theorem lefschetz_tuple (q : Query K (Fin n)) (x : Fin n → Ω) (h : holds id q x) :
    ∃ y : Fin n → AlgebraicClosure K, holds id q y := by
  let closed : Query K Empty := .some n (q.rename Sum.inl)
  have hx : holds id closed (Empty.elim : Empty → Ω) :=
    ⟨x,(holds_rename id Sum.inl q (Sum.elim x Empty.elim)).mpr h⟩
  obtain ⟨y,hy⟩ := (lefschetz_query id Ω (AlgebraicClosure K) closed).mp hx
  exact ⟨y,(holds_rename id Sum.inl q (Sum.elim y Empty.elim)).mp hy⟩

theorem lefschetz_witness [NumberField K] (q : Query K (Fin n)) (x : Fin n → Ω)
    (h : holds id q x) :
    ∃ L : IntermediateField K (AlgebraicClosure K), NumberField L ∧
      FiniteDimensional K L ∧ (∃ α : L, IntermediateField.adjoin K {α} = ⊤) ∧
      ∃ y : Fin n → L, holds id q (fun i => (y i : AlgebraicClosure K)) := by
  obtain ⟨z,hz⟩ := lefschetz_tuple q x h
  obtain ⟨nf,primitive,y,hy⟩ := lefschetz_field (K := K) z
  refine ⟨IntermediateField.adjoin K (Set.range z),nf,?_,primitive,y,?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  · rwa [funext hy]
end Q473Plus.Effect.Degree

