import AtlasAnyClosed
import AtlasClosedRecurse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {K : Type} [Field K]

theorem count473BaseResidual (a : Ranked K) [IrreducibleSpace a.family.B]
    (good : a.family.FibreAt ℂ) {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D)
    (S : TopologicalSpace.Closeds a.family.B) (ne : (S : Set ↥a.family.B)ᶜ.Nonempty)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m) :
    ∃ c : Smaller rank a, c.val.family = a.family.closedRebase S ∧
      ∃ m, Tree c.val m ∧ ∀ n, ({a.family with base := a.family.base ∩
        (S : Set ↥a.family.B)} : GeometricFamily K).occurs n → n ≤ m := by
  have small := complement_dim_lt dim S.isClosed.isOpen_compl ne
  rw [compl_compl] at small
  obtain ⟨c,eq,gc,_,lift⟩ := atlasSmallClosed a S good hd small
  obtain ⟨m,t⟩ := ih c gc
  refine ⟨c,eq,m,t,?_⟩
  intro n occ
  obtain ⟨z,hz,⟨e⟩⟩ := lift n occ
  obtain ⟨fin,le⟩ := t.sound z hz
  exact le_trans (by simpa using Nat.card_le_card_of_injective e e.injective) le

theorem count473FibreResidual (a : Ranked K) (good : a.family.FibreAt ℂ)
    {Y : Scheme.{0}} (j : Y ⟶ a.family.X) [IsClosedImmersion j]
    {r : ℕ} (hr : r < a.r)
    (irr : ∀ b ∈ a.family.base, IrreducibleSpace ↥(a.family.π ⁻¹' {b}))
    (dim : ∀ b ∈ a.family.base, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) ≤ r)
    (proper : ∀ b ∈ a.family.base, ∃ x : ↥(a.family.π ⁻¹' {b}), x.val ∉ Set.range j)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m) :
    ∃ c : Smaller rank a, c.val.r = r ∧ c.val.d = a.d ∧
      c.val.family = ⟨Y,a.family.B,j ≫ a.family.π,a.family.t,
        a.family.base,j ⁻¹' a.family.total⟩ ∧
      ∃ m, Tree c.val m ∧ ∀ n,
        ({a.family with total := a.family.total ∩ Set.range j} : GeometricFamily K).occurs n →
        n ≤ m := by
  let G : GeometricFamily K := ⟨Y,a.family.B,j ≫ a.family.π,a.family.t,
    a.family.base,j ⁻¹' a.family.total⟩
  have gc : G.FibreAt ℂ := good.immersion (G := G) j (inferInstanceAs (IsImmersion j))
    (𝟙 a.family.B) (Category.comp_id (j ≫ a.family.π)).symm
  have fd : ∀ b ∈ G.base,
      topologicalKrullDim ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) < r := by
    intro b hb
    letI := irr b hb
    obtain ⟨x,hx⟩ := proper b hb
    let U : Set ↥(a.family.π ⁻¹' {b}) := Subtype.val ⁻¹' (Set.range j)ᶜ
    have op : IsOpen U := j.isClosedEmbedding.isClosed_range.isOpen_compl.preimage
      continuous_subtype_val
    let f : ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) → ↥(Uᶜ : Set ↥(a.family.π ⁻¹' {b})) :=
      fun y => ⟨⟨j y.val.val,y.val.property⟩,fun h => h ⟨y.val.val,rfl⟩⟩
    have emb : IsInducing f := by
      apply IsInducing.subtypeVal.of_comp_iff.mp
      apply IsInducing.subtypeVal.of_comp_iff.mp
      exact j.isEmbedding.isInducing.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    exact lt_of_le_of_lt emb.topologicalKrullDim_le
      (complement_dim_lt (dim b hb) op ⟨x,hx⟩)
  let c : Smaller rank a := ⟨⟨G,r,a.d,a.base_dim,fd⟩,Prod.Lex.left _ _ hr⟩
  obtain ⟨m,t⟩ := ih c gc
  refine ⟨c,rfl,rfl,rfl,m,t,?_⟩
  intro n occ
  obtain ⟨z,hz,⟨e⟩⟩ := atlasClosedSamples a.family j n occ
  obtain ⟨fin,le⟩ := t.sound z hz
  exact le_trans (by simpa using Nat.card_le_card_of_injective e e.injective) le

#print axioms count473BaseResidual
#print axioms count473FibreResidual
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

