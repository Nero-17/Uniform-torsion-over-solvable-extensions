import Q473StrataOpenFibre86
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

private theorem inducingDouble101 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (j : X → Y) (hj : IsInducing j) (S U : Set X) (T V : Set Y)
    (hs : Set.MapsTo j S T) (hu : Set.MapsTo j U V) :
    topologicalKrullDim ↥(Subtype.val ⁻¹' U : Set ↥S) ≤
    topologicalKrullDim ↥(Subtype.val ⁻¹' V : Set ↥T) := by
  let f : ↥(Subtype.val ⁻¹' U : Set ↥S) → ↥(Subtype.val ⁻¹' V : Set ↥T) :=
    fun y => ⟨⟨j y.val.val, hs y.val.property⟩, hu y.property⟩
  have emb : IsInducing f := by
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact hj.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  exact emb.topologicalKrullDim_le

theorem chartOpenFibreDimension90 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (u g : MvPolynomial (B ⊕ T) K)
    (j : (chartFamily E u).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E u).π)  (b : (chartFamily E u).B) :
    let C := chartFamily E u
    let G := chartFamily E g
    topologicalKrullDim ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {b})) ≤
    topologicalKrullDim ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) := by
    intro C G
    refine inducingDouble101 (fun x => j x) j.isOpenEmbedding.isEmbedding.isInducing
      (C.π ⁻¹' {b}) C.total (G.π ⁻¹' {b}) G.total ?_ (fun _ _ => Set.mem_univ _)
    intro x hx
    change G.π (j x) = b
    rw [← Scheme.Hom.comp_apply, sq]
    exact hx

theorem chartOpenTransfer78 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (u g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E u).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E u).π) :
    Good (chartFamily E u) := by
  have good := chartOpenFibre78 E u g p j sq
  obtain ⟨⟨A,r,d,bd,fd⟩,e,ha⟩ := p
  change A = chartFamily E g at e
  subst A
  let G := chartFamily E g
  let C := chartFamily E u
  have sub : C.base ⊆ G.base := by
    change closure (Set.range C.π) ⊆ closure (Set.range G.π)
    apply closure_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨j x,congrArg (fun t : C.X ⟶ G.B => t x) sq⟩
  letI : LocallyOfFiniteType G.π := ha.π
  have ft : LocallyOfFiniteType C.π := by
    rw [← sq]
    infer_instance
  have inheritDim {X : Type} [TopologicalSpace X] {S T : Set X} (inc : S ⊆ T) :
      topologicalKrullDim ↥S ≤ topologicalKrullDim ↥T := by
    let i : ↥S → ↥T := Set.inclusion inc
    have hi : IsInducing i := by
      apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
      exact IsInducing.subtypeVal
    exact hi.topologicalKrullDim_le
  have dim := lt_of_le_of_lt (inheritDim (closure_mono sub)) ha.dim
  have finiteClosed {X : Scheme.{0}} (S : Set ↥X) (h : IsClosed S) : AtlasFiniteSet (X := X) S := by
    refine ⟨Unit, inferInstance, fun _ => ⊤, fun _ => ⟨S,h⟩, ?_⟩
    intro x
    constructor
    · exact fun hx => ⟨(), Set.mem_univ _, hx⟩
    · rintro ⟨_,_,hx⟩
      exact hx
  have childFd : ∀ b ∈ C.base, topologicalKrullDim ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {b})) < r := by
    intro b hb
    exact lt_of_le_of_lt (chartOpenFibreDimension90 E u g j sq b) (fd b (sub hb))
  refine ⟨⟨C,r,d,lt_of_le_of_lt (inheritDim sub) bd,childFd⟩,rfl,
    ⟨good,ha.t,ft,?_,ha.compactBase,finiteClosed (X := C.B) C.base isClosed_closure,
      finiteClosed (X := C.X) C.total isClosed_univ,dim⟩⟩
  exact inferInstanceAs (CompactSpace (PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E u)))


end Q473Plus.Effect.FiniteProof.Strat23Support
