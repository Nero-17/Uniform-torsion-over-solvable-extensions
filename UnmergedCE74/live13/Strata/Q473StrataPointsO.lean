import AtlasFinitePieces

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

theorem atlasSmoothOpenComplementTree (b : Ranked K) (U : b.family.X.Opens)
    (p q : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨b,trivial⟩))
    (hp : handles ⟨b,trivial⟩
      {b.family with total := b.family.total ∩ (U : Set ↥b.family.X)} p)
    (hq : handles ⟨b,trivial⟩
      {b.family with total := b.family.total ∩ (U : Set ↥b.family.X)ᶜ} q)
    (left : ∀ c ∈ Machine.support p, ∃ n, Tree c.val.val n)
    (right : ∀ c ∈ Machine.support q, ∃ n, Tree c.val.val n) :
    ∃ m, Tree b m ∧ Degree.familyBound b.family m := by
  classical
  have both : handles ⟨b,trivial⟩ b.family (.add p q) := by
    apply handles.combine hp hq
    apply b.family.occurs_split
    intro z hz x
    by_cases h : x.val (IsLocalRing.closedPoint K) ∈ U
    · exact .inl ⟨hz,x.property.2,h⟩
    · exact .inr ⟨hz,x.property.2,h⟩
  have children : ∀ c ∈ Machine.support (.add p q), ∃ n, Tree c.val.val n := by
    intro c hc
    simp only [Machine.support,List.mem_append] at hc
    exact hc.elim (left c) (right c)
  obtain ⟨m,tree⟩ := Tree.join b (.add p q) both children
  exact ⟨m,tree,tree.sound⟩

#print axioms atlasSmoothOpenComplementTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
