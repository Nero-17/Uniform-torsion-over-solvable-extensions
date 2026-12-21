import Q473StrataGenericHitNative30
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry TopologicalSpace Topology

theorem constantPieceNative31 {B : Scheme.{0}} [IsIntegral B] {α : Type*}
    (dim : B → α) (W : B.Opens) (hw : genericPoint B ∈ W)
    (table : ∃ p : Finset (Set ↥B × Set ↥B),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧
      (∀ b : B, ∃ i ∈ p, b ∈ i.1 ∩ i.2) ∧
      (∀ i ∈ p, ∀ b ∈ i.1 ∩ i.2, ∀ c ∈ i.1 ∩ i.2, dim b = dim c)) :
    ∃ V : B.Opens, genericPoint B ∈ V ∧ V ≤ W ∧
      ∀ b ∈ V, dim b = dim (genericPoint B) := by
  obtain ⟨p,lc,cov,eq⟩ := table
  obtain ⟨i,hi,mem⟩ := cov (genericPoint B)
  have allClosed : (Set.univ : Set ↥B) ⊆ i.2 := by
    intro b _
    by_contra h
    have bad : genericPoint B ∈ i.2ᶜ :=
      ((genericPoint_spec B).mem_open_set_iff (lc i hi).2.isOpen_compl).mpr
        (by simpa using (show (i.2ᶜ).Nonempty from ⟨b,h⟩))
    exact bad mem.2
  refine ⟨⟨(W : Set B) ∩ i.1,W.isOpen.inter (lc i hi).1⟩,⟨hw,mem.1⟩,
    fun _ h => h.1,fun b hb => eq i hi b ⟨hb.2,allClosed (Set.mem_univ b)⟩ _ mem⟩

theorem retainedHitNative31 {X B : Scheme.{0}} [IsIntegral B] (p : X ⟶ B)
    (W : B.Opens) (hw : genericPoint B ∈ W) (U : Set X) (d : ℕ)
    (drop : topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ :
      Set ↥(p ⁻¹' {genericPoint B})) < d)
    (table : ∃ t : Finset (Set ↥B × Set ↥B),
      (∀ i ∈ t, IsOpen i.1 ∧ IsClosed i.2) ∧
      (∀ b : B, ∃ i ∈ t, b ∈ i.1 ∩ i.2) ∧
      (∀ i ∈ t, ∀ b ∈ i.1 ∩ i.2, ∀ c ∈ i.1 ∩ i.2,
        topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {b})) =
        topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {c})))) :
    ∃ V : B.Opens, genericPoint B ∈ V ∧ V ≤ W ∧ ∀ b ∈ V,
      ∀ (S : Set X) (C : Set ↥(Subtype.val ⁻¹' S : Set ↥(p ⁻¹' {b}))),
      d ≤ topologicalKrullDim ↥C → ∃ z ∈ C, z.val.val ∈ U := by
  obtain ⟨V,hv,sub,eq⟩ := constantPieceNative31
    (fun b : B => topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {b}))) W hw table
  refine ⟨V,hv,sub,?_⟩
  intro b hb S C high
  have dim := lt_of_eq_of_lt (eq b hb) drop
  by_contra hn
  let k : ↥C → ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {b})) :=
    fun x => ⟨x.val.val, fun hx => hn ⟨x.val,x.property,hx⟩⟩
  have hk : IsInducing k := by
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    change IsInducing (fun x : ↥C => x.val.val)
    exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  exact (not_lt_of_ge (high.trans hk.topologicalKrullDim_le)) dim

#print axioms retainedHitNative31
end Q473Plus.Effect.Payload.GeometricFamily.Ranked



