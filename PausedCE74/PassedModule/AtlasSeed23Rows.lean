import SearchProject21Atlas

namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19

theorem Row.seed23_checks {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (r : Row K) :
    (holds id r.fwd (Empty.elim : Empty → Ω) ∧
      holds id r.bwd (Empty.elim : Empty → Ω)) ↔
    ∀ x : Fin r.width → Ω, holds id r.prior x →
      (holds id r.child x ↔ holds id r.source x ∧ ¬ holds id r.nextOpen x) := by
  constructor
  · exact fun h => r.exact h.1 h.2
  intro h
  rw [Row.fwd, Row.bwd, rowCheck_spec, rowCheck_spec]
  constructor
  · intro x
    rw [holds, Row.missed, holds, rowNeg_spec id (1 : K) rfl]
    exact fun p => (h x p.1).mp p.2
  · intro x
    rw [holds, Row.missed, holds, rowNeg_spec id (1 : K) rfl]
    exact fun p => (h x p.1).mpr p.2

variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ) {a : wideNode J D}

theorem DiagramData.seed23_rows (z : DiagramData J F a) :
    (∀ i < z.depth,
      holds id ((z.diagram cs f N).rows i).fwd
        (Empty.elim : Empty → AlgebraicClosure (F a.2.1)) ∧
      holds id ((z.diagram cs f N).rows i).bwd
        (Empty.elim : Empty → AlgebraicClosure (F a.2.1))) ↔
    ∀ i < z.depth, ∀ x : Fin (z.width i) → AlgebraicClosure (F a.2.1),
      holds id (z.q i) (x ∘ (fun t => z.layout i (.inl t))) →
      (holds id ((z.u i).query F cs f N
          (projectionSlots (z.layout i) (z.pick i) (z.u i).idx)) x ↔
        holds id (rowFormula (layerCoeff F cs f N a.2.1)
          (sourceSlots (z.layout i)) a.2.2.1 a.2.2.2) x ∧
        ¬ holds id (z.q (i+1)) (x ∘ insertHead (z.layout i))) := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [Row.seed23_checks]
  simp only [DiagramData.diagram, boundRow, holds_rename]

#print axioms Row.seed23_checks
#print axioms DiagramData.seed23_rows
end Q473Plus.Effect.FiniteProof.Project19
