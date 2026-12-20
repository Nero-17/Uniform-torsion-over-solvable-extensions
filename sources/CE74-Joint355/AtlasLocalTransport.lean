import AtlasAffinePower
import AtlasBaseOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem atlasLocalTransport {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    (whole : ∀ z, topologicalKrullDim ↥(a.family.π ⁻¹' {z}) < a.r)
    {R S : CommRingCat.{0}} (f : R ⟶ S)
    (e : a.family.X ≅ Spec S) (u : a.family.B ≅ Spec R)
    (sq : e.inv ≫ a.family.π = Spec.map f ≫ u.inv)
    (step : ∀ b : Ranked k, b.family = affineSource f (u.inv ≫ a.family.t)
        (u.inv ⁻¹' a.family.base) (e.inv ⁻¹' a.family.total) →
      b.r = a.r → b.d = a.d → AtlasLocal b →
      (∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r) → ∃ n, Tree b n) :
    ∃ n, Tree a n := by
  let G := affineSource f (u.inv ≫ a.family.t) (u.inv ⁻¹' a.family.base) (e.inv ⁻¹' a.family.total)
  have g : G.FibreAt ℂ := FibreAt.immersion (F := a.family) ha.good (G := G) e.inv
    (inferInstanceAs (IsImmersion e.inv)) u.inv sq
  have bd : topologicalKrullDim ↥G.base < a.d := by
    let l : ↥G.base → ↥a.family.base := fun x => ⟨u.inv x.val,x.property⟩
    have emb : IsInducing l := IsInducing.subtypeVal.of_comp_iff.mp
      (u.inv.isEmbedding.isInducing.comp IsInducing.subtypeVal)
    exact lt_of_le_of_lt emb.topologicalKrullDim_le a.base_dim
  have fib : ∀ b ∈ G.base, topologicalKrullDim ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) < a.r := by
    intro b hb
    let l : ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) →
        ↥(Subtype.val ⁻¹' a.family.total : Set ↥(a.family.π ⁻¹' {u.inv b})) := fun x =>
      ⟨⟨e.inv x.val.val,by
        change (e.inv ≫ a.family.π) x.val.val = u.inv b
        rw [sq]
        exact congrArg (fun z : Spec R => u.inv z) (show Spec.map f x.val.val = b from x.val.property)⟩,x.property⟩
    have emb : IsInducing l := by
      apply IsInducing.subtypeVal.of_comp_iff.mp
      apply IsInducing.subtypeVal.of_comp_iff.mp
      exact e.inv.isEmbedding.isInducing.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    exact lt_of_le_of_lt emb.topologicalKrullDim_le (a.fibre_dim _ hb)
  let b : Ranked k := ⟨G,a.r,a.d,bd,fib⟩
  have := ha.t
  have := ha.π
  have ft : LocallyOfFiniteType (Spec.map f) := by
    have eq : Spec.map f = e.inv ≫ a.family.π ≫ u.hom := by
      rw [← Category.assoc,sq,Category.assoc,u.inv_hom_id,Category.comp_id]
    rw [eq]
    infer_instance
  have dim : topologicalKrullDim ↥(closure G.base) < a.d := by
    have cl : closure G.base ⊆ u.inv ⁻¹' closure a.family.base := by
      apply closure_minimal _ (isClosed_closure.preimage u.inv.continuous)
      intro x hx
      exact subset_closure (show u.inv x ∈ a.family.base from hx)
    let l : ↥(closure G.base) → ↥(closure a.family.base) := fun x => ⟨u.inv x.val,cl x.property⟩
    have emb : IsInducing l := IsInducing.subtypeVal.of_comp_iff.mp
      (u.inv.isEmbedding.isInducing.comp IsInducing.subtypeVal)
    exact lt_of_le_of_lt emb.topologicalKrullDim_le ha.dim
  have gb : AtlasLocal b := ⟨g,inferInstanceAs (LocallyOfFiniteType (u.inv ≫ a.family.t)),
    ft,inferInstanceAs (CompactSpace (Spec S)),inferInstanceAs (CompactSpace (Spec R)),
    ha.base.pull u.inv,ha.total.pull e.inv,dim⟩
  have all : ∀ z, topologicalKrullDim ↥(G.π ⁻¹' {z}) < a.r := by
    intro z
    let l : ↥(G.π ⁻¹' {z}) → ↥(a.family.π ⁻¹' {u.inv z}) := fun x =>
      ⟨e.inv x.val,by
        change (e.inv ≫ a.family.π) x.val = u.inv z
        rw [sq]
        exact congrArg (fun y : Spec R => u.inv y) (show Spec.map f x.val = z from x.property)⟩
    have emb : IsInducing l := IsInducing.subtypeVal.of_comp_iff.mp
      (e.inv.isEmbedding.isInducing.comp IsInducing.subtypeVal)
    exact lt_of_le_of_lt emb.topologicalKrullDim_le (whole _)
  obtain ⟨m,tree⟩ := step b rfl rfl rfl gb all
  apply Tree.join a (.finite m)
  ·
    intro n occ
    suffices h : G.occurs n by
      obtain ⟨z,hz,⟨w⟩⟩ := h
      obtain ⟨fin,le⟩ := tree.sound z hz
      exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective w w.injective) le)
    obtain ⟨x,hx,⟨v⟩⟩ := occ
    have fw : e.hom ≫ Spec.map f = a.family.π ≫ u.hom := by
      apply (cancel_mono u.inv).mp
      rw [Category.assoc,← sq,← Category.assoc,e.hom_inv_id,Category.id_comp,
        Category.assoc,u.hom_inv_id,Category.comp_id]
    refine ⟨x ≫ u.hom,⟨?_,?_⟩,⟨⟨fun i => ⟨(v i).val ≫ e.hom,?_,?_⟩,?_⟩⟩⟩
    · change (x ≫ u.hom) ≫ u.inv ≫ a.family.t = _
      simpa using (show (x ≫ u.hom) ≫ u.inv ≫ a.family.t = 𝟙 _ by
        rw [Category.assoc,u.hom_inv_id_assoc,hx.1])
    · change ((x ≫ u.hom) ≫ u.inv) (IsLocalRing.closedPoint k) ∈ a.family.base
      rw [Category.assoc,u.hom_inv_id,Category.comp_id]
      exact hx.2
    · change ((v i).val ≫ e.hom) ≫ Spec.map f = x ≫ u.hom
      rw [Category.assoc,fw,← Category.assoc,(v i).property.1]
    · change (((v i).val ≫ e.hom) ≫ e.inv) (IsLocalRing.closedPoint k) ∈ a.family.total
      rw [Category.assoc,e.hom_inv_id,Category.comp_id]
      exact (v i).property.2
    · intro i j he
      apply v.injective
      apply Subtype.ext
      exact (cancel_mono e.hom).mp (congrArg Subtype.val he)
  · intro c hc
    simp [Machine.support] at hc
#print axioms atlasLocalTransport
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

