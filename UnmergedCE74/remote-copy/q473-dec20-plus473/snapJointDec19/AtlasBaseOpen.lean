import AtlasClosureInduction
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {k : Type} [Field k]

structure AtlasLocal (a : Ranked k) : Prop where
  good : a.family.FibreAt ℂ
  t : LocallyOfFiniteType a.family.t
  π : LocallyOfFiniteType a.family.π
  compact : CompactSpace a.family.X
  compactBase : CompactSpace a.family.B
  base : AtlasFiniteSet (X:=a.family.B) a.family.base
  total : AtlasFiniteSet (X:=a.family.X) a.family.total
  dim : topologicalKrullDim ↥(closure a.family.base) < a.d

theorem atlasBaseOpen (a : Ranked k) (ha : AtlasLocal a) (U : a.family.B.Opens)
    (aff : IsAffineOpen U) :
    ∃ b : Ranked k, b.family = a.family.rebase U.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasRegular b := by
  have := ha.t
  have := ha.π
  have := ha.compact
  have nb : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have nx : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  have ns : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  let G := a.family.rebase U.ι
  have cl : closure G.base ⊆ U.ι ⁻¹' closure a.family.base := by
    apply closure_minimal _ (isClosed_closure.preimage U.ι.continuous)
    intro x hx
    exact subset_closure (show U.ι x ∈ a.family.base from hx)
  let l : ↥(closure G.base) → ↥(closure a.family.base) := fun x => ⟨U.ι x.val,cl x.property⟩
  have emb : IsInducing l := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact U.ι.isEmbedding.isInducing.comp IsInducing.subtypeVal
  have dim := lt_of_le_of_lt emb.topologicalKrullDim_le ha.dim
  have db : topologicalKrullDim ↥G.base < a.d := by
    let z : ↥G.base → ↥a.family.base := fun x => ⟨U.ι x.val,x.property⟩
    have ez : IsInducing z := by
      apply IsInducing.subtypeVal.of_comp_iff.mp
      exact U.ι.isEmbedding.isInducing.comp IsInducing.subtypeVal
    exact lt_of_le_of_lt ez.topologicalKrullDim_le a.base_dim
  let b : Ranked k := ⟨G,a.r,a.d,db,fun x hx => lt_of_le_of_lt
    (a.family.rebaseDim U.ι x) (a.fibre_dim (U.ι x) hx)⟩
  have gb : G.FibreAt ℂ := ha.good.cartesian (G := G) (pullback.snd U.ι a.family.π) U.ι
    (IsPullback.of_hasPullback U.ι a.family.π).flip
  have cp : CompactSpace G.X := (pullback.snd U.ι a.family.π).isEmbedding.toHomeomorph.symm.compactSpace
  exact ⟨b,rfl,rfl,rfl,gb,inferInstanceAs (LocallyOfFiniteType (U.ι ≫ a.family.t)),
    inferInstanceAs (LocallyOfFiniteType (pullback.fst U.ι a.family.π)),cp,aff,
    ha.base.pull U.ι,ha.total.pull (pullback.snd U.ι a.family.π),dim⟩

theorem atlasLocalTree (a : Ranked k) (ha : AtlasLocal a)
    (solve : ∀ b : Ranked k, b.r = a.r → b.d = a.d → AtlasRegular b → ∃ n, Tree b n) :
    ∃ m, Tree a m := by
  classical
  have := ha.compactBase
  let C := a.family.B.affineCover.finiteSubcover
  let U := fun i : C.I₀ => (C.f i).opensRange
  have aff (i : C.I₀) : IsAffineOpen (U i) := by
    have : IsAffine (C.X i) := by
      unfold C
      erw [a.family.B.affineCover.finiteSubcover_X i]
      apply Scheme.isAffine_affineCover
    exact isAffineOpen_opensRange _
  have cov : iSup U = ⊤ := C.iSup_opensRange
  choose b eq hr hd reg using fun i => atlasBaseOpen a ha (U i) (aff i)
  choose m tree using fun i => solve (b i) (hr i) (hd i) (reg i)
  letI : Fintype C.I₀ := Fintype.ofFinite _
  apply Tree.join a (.finite (Finset.univ.sup m))
  · rintro n ⟨x,hx,⟨e⟩⟩
    have mem : x (IsLocalRing.closedPoint k) ∈ iSup U := by rw [cov]; trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp mem
    obtain ⟨y,hy⟩ := lift_open_field_point (U i) x hi
    have occ : (b i).family.occurs n := by
      rw [eq i]
      exact a.family.rebaseOccurs (U i).ι hx y hy e
    obtain ⟨z,hz,⟨v⟩⟩ := occ
    obtain ⟨fin,le⟩ := (tree i).sound z hz
    exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective v v.injective)
      (le.trans (Finset.le_sup (f:=m) (Finset.mem_univ i))))
  · intro c hc
    simp [Machine.support] at hc
#print axioms atlasLocalTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
