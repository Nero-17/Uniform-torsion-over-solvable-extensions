import AtlasLocalImmersion
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem atlasLocalDrop {K : Type} [Field K] (a : Ranked K) (Z : Set ↥a.family.B)
    (im : Set.range a.family.π ⊆ Z) {D : ℕ} (hd : D < a.d)
    (small : topologicalKrullDim ↥Z < D) (cl : IsClosed Z) (ha : AtlasLocal a) :
    ∃ c : Smaller rank a, AtlasLocal c.val ∧
      ∀ n, a.family.occurs n → n = 0 ∨ c.val.family.occurs n := by
  let G : GeometricFamily K := {a.family with base := a.family.base ∩ Z}
  have le : a.family.base ∩ Z ⊆ Z := Set.inter_subset_right
  have ind : Topology.IsInducing (Set.inclusion le) := by
    constructor
    exact (induced_compose (f := Set.inclusion le) (g := (Subtype.val : ↥Z → ↥a.family.B))).symm
  let c : Ranked K := ⟨G,a.r,D,lt_of_le_of_lt ind.topologicalKrullDim_le small,
    fun b hb => a.fibre_dim b hb.1⟩
  have hbase : AtlasFiniteSet (X:=a.family.B) G.base := by
    obtain ⟨I,f,U,V,h⟩ := ha.base
    refine ⟨I,f,U,fun i => V i ⊓ (⟨Z,cl⟩ : TopologicalSpace.Closeds a.family.B),?_⟩
    intro x
    change (x ∈ a.family.base ∧ x ∈ Z) ↔ ∃ i, x ∈ U i ∧ x ∈ V i ∧ x ∈ Z
    rw [h x]
    constructor
    · rintro ⟨⟨i,hu,hv⟩,hz⟩
      exact ⟨i,hu,hv,hz⟩
    · rintro ⟨i,hu,hv,hz⟩
      exact ⟨⟨i,hu,hv⟩,hz⟩
  have hcl : closure G.base ⊆ Z := closure_minimal le cl
  have emb : Topology.IsInducing (Set.inclusion hcl) := by
    constructor
    exact (induced_compose (f := Set.inclusion hcl) (g := (Subtype.val : ↥Z → ↥a.family.B))).symm
  have hc : AtlasLocal c := ⟨ha.good,ha.t,ha.π,ha.compact,ha.compactBase,hbase,ha.total,
    lt_of_le_of_lt emb.topologicalKrullDim_le small⟩
  refine ⟨⟨c,Prod.Lex.right _ hd⟩,hc,?_⟩
  rintro n ⟨b,hb,⟨e⟩⟩
  by_cases hn : n = 0
  · exact Or.inl hn
  let x := e ⟨0,Nat.pos_of_ne_zero hn⟩
  have hit : b (IsLocalRing.closedPoint K) ∈ Z := by
    apply im
    exact ⟨x.val (IsLocalRing.closedPoint K),
      congrArg (fun f : Spec (CommRingCat.of K) ⟶ a.family.B => f (IsLocalRing.closedPoint K)) x.property.1⟩
  exact Or.inr ⟨b,⟨hb.1,hb.2,hit⟩,⟨e⟩⟩

#print axioms atlasLocalDrop
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

