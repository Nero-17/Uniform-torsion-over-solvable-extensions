import Q473StrataClosedPrefixGood
import AtlasStrat23FibreLE
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem chartOpenPrefixGood24 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E (q*g)).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E (q*g)).π) :
    Good (chartFamily E (q*g)) := by
  obtain ⟨⟨A,r,d,bd,fd⟩,e,ha⟩ := p
  change A = chartFamily E g at e
  subst A
  let G := chartFamily E g
  let C := chartFamily E (q*g)
  have good : C.FibreAt ℂ := ha.good.immersion (G := C) j
    (inferInstanceAs (IsImmersion j)) (𝟙 G.B) (sq.trans (Category.comp_id _).symm)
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
    let f : ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {b})) →
        ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) :=
      fun y => ⟨⟨j y.val.val, by
        change G.π (j y.val.val) = b
        rw [← Scheme.Hom.comp_apply, sq]
        exact y.val.property⟩, Set.mem_univ _⟩
    have emb : IsInducing f := by
      apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
      apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
      exact j.isOpenEmbedding.isEmbedding.isInducing.comp
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    exact lt_of_le_of_lt emb.topologicalKrullDim_le (fd b (sub hb))
  refine ⟨⟨C,r,d,lt_of_le_of_lt (inheritDim sub) bd,childFd⟩,rfl,
    ⟨good,ha.t,ft,?_,ha.compactBase,finiteClosed (X := C.B) C.base isClosed_closure,
      finiteClosed (X := C.X) C.total isClosed_univ,dim⟩⟩
  exact inferInstanceAs (CompactSpace (PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g))))

theorem chartInnerGood24 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (b q g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E (q*g)).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E (q*g)).π) :
    Good (chartFamily (b :: E) (q*g)) :=
  chartPrefixGood24 E b (q*g) (chartOpenPrefixGood24 E q g p j sq)

#print axioms chartInnerGood24
end Q473Plus.Effect.FiniteProof.Strat23Support
