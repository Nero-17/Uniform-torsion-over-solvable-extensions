import AtlasRegularLocal
import AtlasBaseOpen
import SameLeaf65
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem sameFiniteShrink68 {K : Type} [Field K] (a : Ranked K) (ha : AtlasLocal a)
    [IsIntegral a.family.B] {ι : Type*} (S : Finset ι) (V : ι → a.family.B.Opens)
    (W : a.family.B.Opens) (y : a.family.B) (hy : y ∈ W) (mem : ∀ i ∈ S, y ∈ V i) :
    ∃ U : a.family.B.Opens, y ∈ U ∧ IsAffineOpen U ∧ U ≤ W ∧
      (∀ i ∈ S, U ≤ V i) ∧ IsIntegral U ∧ IsOpenImmersion (pullback.snd U.ι a.family.π) ∧
      ∃ b : Ranked K, b.family = a.family.rebase U.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b := by
  classical
  have common : ∃ D : a.family.B.Opens, y ∈ D ∧ D ≤ W ∧ ∀ i ∈ S, D ≤ V i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨W,hy,le_rfl,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨D,hD,lD,below⟩ := ih (fun j hj => mem j (Finset.mem_insert_of_mem hj))
      refine ⟨D ⊓ V i,⟨hD,mem i (Finset.mem_insert_self _ _)⟩,inf_le_left.trans lD,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact inf_le_right
      · exact inf_le_left.trans (below j h)
  obtain ⟨D,hD,lD,below⟩ := common
  obtain ⟨_,⟨U,aff,rfl⟩,mU,sub⟩ := a.family.B.isBasis_affineOpens.exists_subset_of_mem_open hD D.isOpen
  have le : U ≤ D := sub
  letI : Nonempty U := ⟨⟨y,mU⟩⟩
  obtain ⟨b,e,hr,hd,hb⟩ := atlasBaseOpen a ha U aff
  exact ⟨U,mU,aff,le.trans lD,fun i hi => le.trans (below i hi),inferInstance,
    inferInstance,b,e,hr,hd,hb.toLocal⟩

theorem closureEffectiveCount68 {X B : Type*} [TopologicalSpace B] (p : X → B)
    (T : Set X) (b : B) (hb : b ∈ closure (p '' T)) (m : ℕ)
    (v : Fin m ↪ ↥(Subtype.val ⁻¹' T : Set ↥(p ⁻¹' {b}))) :
    b ∈ p '' T ∨ m = 0 := by
  by_cases h : b ∈ p '' T
  · exact Or.inl h
  letI := closureNewPointEmpty65 p T b ⟨hb,h⟩
  exact Or.inr (Nat.eq_zero_of_not_pos (fun hm => isEmptyElim (v ⟨0,hm⟩)))

#print axioms sameFiniteShrink68
#print axioms closureEffectiveCount68
end Q473Plus.Effect.FiniteProof
