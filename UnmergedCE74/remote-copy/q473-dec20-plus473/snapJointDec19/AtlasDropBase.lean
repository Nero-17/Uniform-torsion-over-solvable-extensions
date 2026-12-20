import Q473Plus.Effect.ComplexAffine
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem atlasDropBase {K : Type} [Field K] (a : Ranked K) (Z : Set ↥a.family.B)
    (im : Set.range a.family.π ⊆ Z) {D : ℕ} (hd : D < a.d)
    (small : topologicalKrullDim ↥Z < D) (good : a.family.FibreAt ℂ) :
    ∃ c : Smaller rank a, c.val.family.FibreAt ℂ ∧
      ∀ n, a.family.occurs n → n = 0 ∨ c.val.family.occurs n := by
  let G : GeometricFamily K := {a.family with base := a.family.base ∩ Z}
  have le : a.family.base ∩ Z ⊆ Z := Set.inter_subset_right
  have ind : Topology.IsInducing (Set.inclusion le) := by
    constructor
    exact (induced_compose (f := Set.inclusion le) (g := (Subtype.val : ↥Z → ↥a.family.B))).symm
  let c : Ranked K := ⟨G,a.r,D,lt_of_le_of_lt ind.topologicalKrullDim_le small,
    fun b hb => a.fibre_dim b hb.1⟩
  refine ⟨⟨c,Prod.Lex.right _ hd⟩,good,?_⟩
  rintro n ⟨b,hb,⟨e⟩⟩
  by_cases hn : n = 0
  · exact Or.inl hn
  let x := e ⟨0,Nat.pos_of_ne_zero hn⟩
  have hit : b (IsLocalRing.closedPoint K) ∈ Z := by
    apply im
    exact ⟨x.val (IsLocalRing.closedPoint K),
      congrArg (fun f : Spec (CommRingCat.of K) ⟶ a.family.B => f (IsLocalRing.closedPoint K)) x.property.1⟩
  exact Or.inr ⟨b,⟨hb.1,hb.2,hit⟩,⟨e⟩⟩

#print axioms atlasDropBase
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
