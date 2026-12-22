import SearchProject19Read
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r : ℕ}

def totalQuery (dom : Query K (Fin p)) (graph : Query K (Fin r ⊕ Fin p)) :
    Query K Empty :=
  .all p (.imp (rename Sum.inl dom)
    (.some r (rename (Sum.map id Sum.inl) graph)))

def outsideQuery (graph : Query K (Fin r ⊕ Fin p)) (outside : Query K (Fin r)) :
    Query K Empty :=
  .all p (.all r (.imp (rename (Sum.map id Sum.inl) graph)
    (rename Sum.inl outside)))

theorem image_spec (dom : Query K (Fin p)) (graph : Query K (Fin r ⊕ Fin p))
    (outside : Query K (Fin r))
    (total : holds id (totalQuery dom graph) (Empty.elim : Empty → Ω))
    (single : holds id (fibreLeaf 1 graph 1) (Empty.elim : Empty → Ω))
    (valid : holds id (outsideQuery graph outside) (Empty.elim : Empty → Ω))
    (x : Fin p → Ω) (hx : holds id dom x) :
    (∃! y : Fin r → Ω, holds id graph (Sum.elim y x)) ∧
      ∀ y : Fin r → Ω, holds id graph (Sum.elim y x) → holds id outside y := by
  have re : ∀ y : Fin r → Ω,
      (Sum.elim y (Sum.elim x (Empty.elim : Empty → Ω))) ∘
      (Sum.map (id : Fin r → Fin r) (Sum.inl : Fin p → Fin p ⊕ Empty)) =
      Sum.elim y x := by
    intro y
    funext j
    cases j <;> rfl
  rw [totalQuery, holds] at total
  specialize total x
  rw [holds, holds_rename, holds] at total
  obtain ⟨y,hy⟩ := total hx
  rw [holds_rename, re] at hy
  constructor
  · refine ⟨y, hy, ?_⟩
    intro z hz
    by_contra ne
    let v : Fin 2 → Fin r → Ω := ![z,y]
    have inj : Function.Injective v := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [v, ne, Ne.symm ne] at *
    have mem : ∀ i, holds id graph (Sum.elim (v i) x) := by
      intro i
      fin_cases i
      · exact hz
      · exact hy
    exact (fibreLeaf_spec id (1 : K) rfl graph 1).mp single x
      (fun ij => v ij.1 ij.2) ⟨mem, inj⟩
  · intro z hz
    rw [outsideQuery, holds] at valid
    specialize valid x
    rw [holds] at valid
    specialize valid z
    rw [holds, holds_rename, re, holds_rename] at valid
    exact valid hz

#print axioms image_spec
end Q473Plus.Effect.FiniteProof.Project19
