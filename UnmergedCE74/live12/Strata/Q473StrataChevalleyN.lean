import Q473StrataSameK

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem avoidFiniteLocallyClosed {X : Type*} [TopologicalSpace X]
    (η : X) (g : ∀ U : Set X, IsOpen U → U.Nonempty → η ∈ U)
    (S : Set X) (avoid : η ∉ S)
    (pieces : ∃ p : Finset (Set X × Set X),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧ S = ⋃ i ∈ p, i.1 ∩ i.2) :
    η ∉ closure S := by
  classical
  obtain ⟨p,h,rfl⟩ := pieces
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p hi ih =>
    rw [Finset.set_biUnion_insert] at avoid ⊢
    rw [closure_union]
    refine fun e => e.elim (fun a => ?_) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun b => avoid (Or.inr b)))
    obtain ⟨op,cl⟩ := h i (Finset.mem_insert_self _ _)
    have ne : i.1.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.empty_inter, closure_empty] at a
      exact a
    exact avoid (Or.inl ⟨g _ op ne, closure_minimal Set.inter_subset_right cl a⟩)

theorem shrinkOffBadImage {k : Type} [Field k] [CharZero k]
    (a : Ranked k) (ha : AtlasLocal a) [IsIntegral a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D) (lt : D < a.d)
    (η : a.family.B)
    (g : ∀ U : Set ↥a.family.B, IsOpen U → U.Nonempty → η ∈ U)
    (bad : Set ↥a.family.B) (avoid : η ∉ bad)
    (pieces : ∃ p : Finset (Set ↥a.family.B × Set ↥a.family.B),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧ bad = ⋃ i ∈ p, i.1 ∩ i.2) :
    ∃ (V : a.family.B.Opens) (c : Smaller rank a),
      η ∈ V ∧ Disjoint (V : Set ↥a.family.B) bad ∧
      topologicalKrullDim ↥((V : Set ↥a.family.B)ᶜ) < D ∧
      c.val.family = a.family.closedRebase ⟨(V : Set ↥a.family.B)ᶜ,V.isOpen.isClosed_compl⟩ ∧
      AtlasLocal c.val := by
  let V : a.family.B.Opens := ⟨(closure bad)ᶜ,isClosed_closure.isOpen_compl⟩
  have mem : η ∈ V := avoidFiniteLocallyClosed η g bad avoid pieces
  have ne : (V : Set ↥a.family.B).Nonempty := ⟨η,mem⟩
  have eq := a.closedOpenChild_family V D lt dim ne
  have drop := complement_dim_lt dim V.isOpen ne
  exact ⟨V,a.closedOpenChild V D lt dim ne,mem,
    Set.disjoint_left.mpr (fun _ hx hy => hx (subset_closure hy)),drop,eq,ha.closed _ eq drop⟩

#print axioms avoidFiniteLocallyClosed
#print axioms shrinkOffBadImage
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
