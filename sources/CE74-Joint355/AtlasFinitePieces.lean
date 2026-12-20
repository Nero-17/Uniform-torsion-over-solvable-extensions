import Q473Plus.Effect.SampleSplit
import Q473Plus.Effect.LocalTree
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {P : Ranked K → Prop} {a : Subtype P}

theorem atlasFinitePieces (F : GeometricFamily K) {ι : Type} (s : Finset ι)
    (T : ι → Set ↥F.X)
    (p : ι → Strata (Smaller (measure P) a))
    (valid : ∀ i ∈ s, handles a {F with total := T i} (p i))
    (cover : ∀ b, F.valid b → ∀ x : F.points b,
      ∃ i ∈ s, x.val (IsLocalRing.closedPoint K) ∈ T i) :
    ∃ q, handles a F q ∧ ∀ c ∈ Machine.support q, ∃ i ∈ s, c ∈ Machine.support (p i) := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨.finite 0,?_,?_⟩
    · rintro k ⟨b,hb,⟨e⟩⟩
      apply Represents.finite
      by_contra! hk
      obtain ⟨i,hi,_⟩ := cover b hb (e ⟨0,hk⟩)
      exact Finset.notMem_empty i hi
    · simp [Machine.support]
  | @insert i s hi ih =>
    let G : GeometricFamily K := {F with total := F.total ∩ (T i)ᶜ}
    have rest : ∀ b, G.valid b → ∀ x : G.points b,
        ∃ j ∈ s, x.val (IsLocalRing.closedPoint K) ∈ T j := by
      intro b hb x
      obtain ⟨j,hj,hx⟩ := cover b hb ⟨x.val,x.property.1,x.property.2.1⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (x.property.2.2 hx).elim
      · exact ⟨j,hj,hx⟩
    obtain ⟨q,hq,hc⟩ := ih G T (fun j hj => valid j (Finset.mem_insert_of_mem hj)) rest
    refine ⟨.add (p i) q,handles.combine (valid i (Finset.mem_insert_self _ _)) hq ?_,?_⟩
    · apply F.occurs_split
      intro b hb x
      by_cases h : x.val (IsLocalRing.closedPoint K) ∈ T i
      · exact .inl ⟨hb,h⟩
      · exact .inr ⟨hb,x.property.2,h⟩
    · intro c h
      simp only [Machine.support, List.mem_append] at h
      rcases h with h | h
      · exact ⟨i,Finset.mem_insert_self _ _,h⟩
      · obtain ⟨j,hj,h⟩ := hc c h
        exact ⟨j,Finset.mem_insert_of_mem hj,h⟩
theorem atlasFiniteTree (b : Ranked K) {ι : Type} (s : Finset ι)
    (T : ι → Set ↥b.family.X)
    (p : ι → Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨b,trivial⟩))
    (valid : ∀ i ∈ s, handles ⟨b,trivial⟩ {b.family with total := T i} (p i))
    (cover : ∀ z, b.family.valid z → ∀ x : b.family.points z,
      ∃ i ∈ s, x.val (IsLocalRing.closedPoint K) ∈ T i)
    (children : ∀ i ∈ s, ∀ c ∈ Machine.support (p i), ∃ m, Tree c.val.val m) :
    ∃ m, Tree b m ∧ Degree.familyBound b.family m := by
  obtain ⟨q,hq,source⟩ := atlasFinitePieces b.family s T p valid cover
  have sub : ∀ c ∈ Machine.support q, ∃ m, Tree c.val.val m := by
    intro c hc
    obtain ⟨i,hi,h⟩ := source c hc
    exact children i hi c h
  obtain ⟨m,tree⟩ := Tree.join b q hq sub
  exact ⟨m,tree,tree.sound⟩

#print axioms atlasFiniteTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

