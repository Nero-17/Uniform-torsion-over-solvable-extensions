import AtlasActiveDim
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {k : Type} [Field k]

theorem atlasLocallyClosed (a : Ranked k) (U : a.family.X.Opens) (Z : Closeds a.family.X)
    (active : (U : Set ↥a.family.X) ∩ (Z : Set ↥a.family.X) ⊆
      a.family.total ∩ a.family.π ⁻¹' a.family.base)
    (good : a.family.FibreAt ℂ) :
    ∃ (Y : Scheme.{0}) (j : Y ⟶ a.family.X), IsImmersion j ∧
      Set.range j = (U : Set ↥a.family.X) ∩ (Z : Set ↥a.family.X) ∧
      (∀ b, topologicalKrullDim ↥((j ≫ a.family.π) ⁻¹' {b}) < a.r) ∧
      ∃ c : Ranked k, c.family = ⟨Y,a.family.B,j ≫ a.family.π,a.family.t,
          a.family.base,Set.univ⟩ ∧ c.r = a.r ∧ c.d = a.d ∧ ComplexPromised c ∧
        ∀ n, ({a.family with total := (U : Set ↥a.family.X) ∩ (Z : Set ↥a.family.X)} :
          GeometricFamily k).occurs n → c.family.occurs n := by
  let i := (vanishingIdeal Z).subschemeι
  let V := i ⁻¹ᵁ U
  let j := V.ι ≫ i
  have hr : Set.range i = (Z : Set ↥a.family.X) := by
    unfold i
    rw [range_subschemeι,coe_support_vanishingIdeal]
  have hj : Set.range j = (U : Set ↥a.family.X) ∩ (Z : Set ↥a.family.X) := by
    rw [← hr]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.property,⟨V.ι y,rfl⟩⟩
    · rintro ⟨hy,z,rfl⟩
      exact ⟨⟨z,hy⟩,rfl⟩
  have im : IsImmersion j := by unfold j; infer_instance
  have fib := atlasActiveDim a j (by rw [hj]; exact active)
  let G : GeometricFamily k := ⟨V.toScheme,a.family.B,j ≫ a.family.π,a.family.t,
    a.family.base,Set.univ⟩
  have dim : ∀ b ∈ G.base, topologicalKrullDim ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) < a.r :=
    fun b _ => lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (fib b)
  let c : Ranked k := ⟨G,a.r,a.d,a.base_dim,dim⟩
  have gc : G.FibreAt ℂ := good.immersion (G := G) j im (𝟙 a.family.B)
    (Category.comp_id (j ≫ a.family.π)).symm
  refine ⟨V.toScheme,j,im,hj,fib,c,rfl,rfl,rfl,gc,?_⟩
  rintro n ⟨b,hb,⟨e⟩⟩
  have lift (l : Fin n) : ∃ y : Spec (CommRingCat.of k) ⟶ V.toScheme, y ≫ j = (e l).val := by
    have h : Set.range (e l).val ⊆ Set.range i := by
      rintro _ ⟨z,rfl⟩
      rw [hr,Subsingleton.elim z (IsLocalRing.closedPoint k)]
      exact (e l).property.2.2
    obtain ⟨y,hy⟩ := closed_factor (e l).val i h
    have hy' : y (IsLocalRing.closedPoint k) ∈ V := by
      change (y ≫ i) (IsLocalRing.closedPoint k) ∈ U
      rw [hy]
      exact (e l).property.2.1
    obtain ⟨w,hw⟩ := lift_open_field_point V y hy'
    exact ⟨w,by unfold j; rw [← Category.assoc,hw,hy]⟩
  choose y hy using lift
  refine ⟨b,hb,⟨⟨fun l => ⟨y l,?_,Set.mem_univ _⟩,?_⟩⟩⟩
  · change y l ≫ j ≫ a.family.π = b
    rw [← Category.assoc,hy]
    exact (e l).property.1
  · intro l m he
    have eq : y l = y m := congrArg Subtype.val he
    apply e.injective
    apply Subtype.ext
    rw [← hy,← hy,eq]
#print axioms atlasLocallyClosed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
