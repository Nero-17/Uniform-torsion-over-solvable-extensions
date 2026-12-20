import Q473StrataTreeF

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem atlasActualPrincipalResidual {K : Type} [Field K] (a : Ranked K)
    (ha : AtlasLocal a) [IsIntegral a.family.B] {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D)
    {V : a.family.B.Opens} (s : Γ(a.family.B, V)) (hs : s ≠ 0)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m) :
    ∃ b : Ranked K, b.family = {a.family with base := a.family.base ∩
      (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ} ∧ b.r = a.r ∧ b.d = a.d ∧
      AtlasLocal b ∧ ∃ m, Tree b m := by
  let Z : Set ↥a.family.B := (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ
  have cl : IsClosed Z := (a.family.B.basicOpen s).isOpen.isClosed_compl
  have small : topologicalKrullDim ↥Z < a.d :=
    lt_of_le_of_lt (topologicalKrullDim_subspace_le _ Z) (dim.trans_lt (by exact_mod_cast hd))
  let G : GeometricFamily K := {a.family with base := a.family.base ∩ Z}
  have le : G.base ⊆ Z := Set.inter_subset_right
  have ind : IsInducing (Set.inclusion le) := by
    constructor
    exact (induced_compose (f := Set.inclusion le) (g := (Subtype.val : ↥Z → ↥a.family.B))).symm
  let b : Ranked K := ⟨G,a.r,a.d,lt_of_le_of_lt ind.topologicalKrullDim_le small,
    fun x hx => a.fibre_dim x hx.1⟩
  have base : AtlasFiniteSet (X:=a.family.B) G.base := by
    obtain ⟨I,f,U,W,h⟩ := ha.base
    refine ⟨I,f,U,fun i => W i ⊓ (⟨Z,cl⟩ : TopologicalSpace.Closeds a.family.B),?_⟩
    intro x
    change (x ∈ a.family.base ∧ x ∈ Z) ↔ ∃ i, x ∈ U i ∧ x ∈ W i ∧ x ∈ Z
    rw [h x]
    constructor
    · rintro ⟨⟨i,hu,hw⟩,hz⟩
      exact ⟨i,hu,hw,hz⟩
    · rintro ⟨i,hu,hw,hz⟩
      exact ⟨⟨i,hu,hw⟩,hz⟩
  have hcl : closure G.base ⊆ Z := closure_minimal le cl
  have emb : IsInducing (Set.inclusion hcl) := by
    constructor
    exact (induced_compose (f := Set.inclusion hcl) (g := (Subtype.val : ↥Z → ↥a.family.B))).symm
  have hb : AtlasLocal b := ⟨ha.good,ha.t,ha.π,ha.compact,ha.compactBase,base,ha.total,
    lt_of_le_of_lt emb.topologicalKrullDim_le small⟩
  letI : IsIntegral b.family.B := inferInstanceAs (IsIntegral a.family.B)
  refine ⟨b,rfl,rfl,rfl,hb,?_⟩
  exact atlasLocalPrincipalResidualTree b hb hd dim (V := V) s hs le
    (fun c hc => ih ⟨c.val,c.property⟩ hc)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
