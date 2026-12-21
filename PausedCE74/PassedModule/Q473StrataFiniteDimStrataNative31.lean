import Mathlib.Topology.NoetherianSpace
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open TopologicalSpace

theorem finiteDimStrataNative31 {B α : Type*} [TopologicalSpace B] [NoetherianSpace B]
    (dim : B → α)
    (seed : ∀ Z : Set B, IsClosed Z → IsIrreducible Z →
      ∃ U : Set B, IsOpen U ∧ (Z ∩ U).Nonempty ∧
        ∀ b ∈ U ∩ Z, ∀ c ∈ U ∩ Z, dim b = dim c) :
    ∃ p : Finset (Set B × Set B),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧
      (∀ b : B, ∃ i ∈ p, b ∈ i.1 ∩ i.2) ∧
      (∀ i ∈ p, ∀ b ∈ i.1 ∩ i.2, ∀ c ∈ i.1 ∩ i.2, dim b = dim c) := by
  classical
  let good := fun i : Set B × Set B => IsOpen i.1 ∧ IsClosed i.2 ∧
    ∀ b ∈ i.1 ∩ i.2, ∀ c ∈ i.1 ∩ i.2, dim b = dim c
  have aux (O : Opens B) : ∃ p : Finset (Set B × Set B),
      (∀ i ∈ p, good i) ∧ (∀ b : B, b ∉ O → ∃ i ∈ p, b ∈ i.1 ∩ i.2) := by
    have wf : WellFounded ((· > ·) : Opens B → Opens B → Prop) := wellFounded_gt
    induction O using wf.induction with
    | h O ih =>
      let Z : Set B := (O : Set B)ᶜ
      have step (U : Set B) (hu : IsOpen U) (meet : (Z ∩ U).Nonempty) :
          ∃ p : Finset (Set B × Set B), (∀ i ∈ p, good i) ∧
            (∀ b : B, b ∉ O → b ∉ U → ∃ i ∈ p, b ∈ i.1 ∩ i.2) := by
        let V : Opens B := ⟨U,hu⟩
        have lt : O < O ⊔ V := by
          refine lt_of_le_not_ge le_sup_left ?_
          obtain ⟨x,hx,hxu⟩ := meet
          intro h
          exact hx (h (show x ∈ O ⊔ V from Or.inr hxu))
        obtain ⟨p,hp,cov⟩ := ih (O ⊔ V) lt
        exact ⟨p,hp,fun b hb hn => cov b (fun h => Or.elim h hb hn)⟩
      by_cases ne : Z.Nonempty
      · by_cases irr : IsPreirreducible Z
        · obtain ⟨U,hu,meet,eq⟩ := seed Z O.isOpen.isClosed_compl ⟨ne,irr⟩
          obtain ⟨p,hp,cov⟩ := step U hu meet
          refine ⟨insert (U,Z) p,?_,?_⟩
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | h
            · exact ⟨hu,O.isOpen.isClosed_compl,eq⟩
            · exact hp _ h
          · intro b hb
            by_cases h : b ∈ U
            · exact ⟨(U,Z),Finset.mem_insert_self _ _,h,hb⟩
            obtain ⟨i,hi,bi⟩ := cov b hb h
            exact ⟨i,Finset.mem_insert_of_mem hi,bi⟩
        · unfold IsPreirreducible at irr
          simp only [not_forall, not_imp] at irr
          obtain ⟨U,V,hu,hv,mu,mv,none⟩ := irr
          obtain ⟨p,hp,cp⟩ := step U hu mu
          obtain ⟨q,hq,cq⟩ := step V hv mv
          refine ⟨p ∪ q,fun i hi => (Finset.mem_union.mp hi).elim (hp i) (hq i),?_⟩
          intro b hb
          by_cases h : b ∈ U
          · have hn : b ∉ V := fun hvb => none ⟨b,hb,h,hvb⟩
            obtain ⟨i,hi,bi⟩ := cq b hb hn
            exact ⟨i,Finset.mem_union.mpr (Or.inr hi),bi⟩
          obtain ⟨i,hi,bi⟩ := cp b hb h
          exact ⟨i,Finset.mem_union.mpr (Or.inl hi),bi⟩
      · exact ⟨∅,by simp,fun b hb => (ne ⟨b,hb⟩).elim⟩
  obtain ⟨p,hp,cov⟩ := aux ⊥
  exact ⟨p,fun i hi => ⟨(hp i hi).1,(hp i hi).2.1⟩,
    fun b => cov b (by simp),fun i hi => (hp i hi).2.2⟩

#print axioms finiteDimStrataNative31
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

