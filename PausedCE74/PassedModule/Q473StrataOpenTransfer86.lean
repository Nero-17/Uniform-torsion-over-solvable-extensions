import Q473StrataOpenFibre86
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem transferBaseNative {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    (j : X ⟶ Y) (sq : j ≫ g = f) :
    closure (Set.range f) ⊆ closure (Set.range g) := by
  apply closure_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨j x,congrArg (fun t : X ⟶ S => t x) sq⟩

private theorem transferFtNative {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    (j : X ⟶ Y) [IsOpenImmersion j] (sq : j ≫ g = f) [LocallyOfFiniteType g] :
    LocallyOfFiniteType f := by
  rw [← sq]
  infer_instance

private theorem transferFiberNative {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    (j : X ⟶ Y) [IsOpenImmersion j] (sq : j ≫ g = f) (b : S) :
    topologicalKrullDim ↥(Subtype.val ⁻¹' (Set.univ : Set X) : Set ↥(f ⁻¹' {b})) ≤
      topologicalKrullDim ↥(Subtype.val ⁻¹' (Set.univ : Set Y) : Set ↥(g ⁻¹' {b})) := by
  let i : ↥(Subtype.val ⁻¹' (Set.univ : Set X) : Set ↥(f ⁻¹' {b})) →
      ↥(Subtype.val ⁻¹' (Set.univ : Set Y) : Set ↥(g ⁻¹' {b})) :=
    fun y => ⟨⟨j y.val.val, by
      change g (j y.val.val) = b
      rw [← Scheme.Hom.comp_apply, sq]
      exact y.val.property⟩, Set.mem_univ _⟩
  have emb : IsInducing i := by
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact j.isOpenEmbedding.isEmbedding.isInducing.comp
      (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  exact emb.topologicalKrullDim_le

private def transferFamilyNative {K : Type} [Field K] {X S : Scheme.{0}}
    (f : X ⟶ S) (t : S ⟶ Spec (CommRingCat.of K)) : GeometricFamily K :=
  ⟨X,S,f,t,closure (Set.range f),Set.univ⟩

private theorem transferGoodNative {K : Type} [Field K] {X Y S : Scheme.{0}}
    (f : X ⟶ S) (g : Y ⟶ S) (t : S ⟶ Spec (CommRingCat.of K))
    (p : Good (transferFamilyNative g t))
    (j : X ⟶ Y) [IsOpenImmersion j] (sq : j ≫ g = f)
    (good : (transferFamilyNative f t).FibreAt ℂ) (compact : CompactSpace X) :
    Good (transferFamilyNative f t) := by
  obtain ⟨⟨A,r,d,bd,fd⟩,e,ha⟩ := p
  change A = transferFamilyNative g t at e
  subst A
  let G := transferFamilyNative g t
  let C := transferFamilyNative f t
  have sub : C.base ⊆ G.base := transferBaseNative C.π G.π j sq
  letI : LocallyOfFiniteType G.π := ha.π
  have ft : LocallyOfFiniteType C.π := transferFtNative C.π G.π j sq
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
    exact lt_of_le_of_lt (transferFiberNative C.π G.π j sq b) (fd b (sub hb))
  refine ⟨⟨C,r,d,lt_of_le_of_lt (inheritDim sub) bd,childFd⟩,rfl,
    ⟨good,ha.t,ft,?_,ha.compactBase,finiteClosed (X := C.B) C.base isClosed_closure,
      finiteClosed (X := C.X) C.total isClosed_univ,dim⟩⟩
  exact compact

theorem chartOpenTransfer78 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (u g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E u).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E u).π) :
    Good (chartFamily E u) := by
  exact transferGoodNative (chartFamily E u).π (chartFamily E g).π (chartFamily E g).t p j sq
    (chartOpenFibre78 E u g p j sq)
    (inferInstanceAs (CompactSpace (PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E u))))

end Q473Plus.Effect.FiniteProof.Strat23Support
