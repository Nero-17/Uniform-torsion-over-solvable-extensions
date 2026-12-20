import AtlasAffinePower
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem atlasAffineTransport {k : Type} [Field k] (a : Ranked k) (ha : ComplexPromised a)
    {R S : CommRingCat.{0}} (f : R ⟶ S)
    (e : a.family.X ≅ Spec S) (u : a.family.B ≅ Spec R)
    (sq : e.inv ≫ a.family.π = Spec.map f ≫ u.inv)
    (step : ∀ b : Ranked k, b.family = affineSource f (u.inv ≫ a.family.t)
        (u.inv ⁻¹' a.family.base) (e.inv ⁻¹' a.family.total) →
      b.r = a.r → b.d = a.d → ∀ h : ComplexPromised b, ComplexPromisedStep ⟨b,h⟩) :
    ComplexPromisedStep ⟨a,ha⟩ := by
  let G := affineSource f (u.inv ≫ a.family.t) (u.inv ⁻¹' a.family.base) (e.inv ⁻¹' a.family.total)
  have g : G.FibreAt ℂ := FibreAt.immersion (F := a.family) ha (G := G) e.inv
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
  obtain ⟨p,hp⟩ := step b rfl rfl rfl g
  refine ⟨p,?_⟩
  intro n occ
  apply hp n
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
#print axioms atlasAffineTransport
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
