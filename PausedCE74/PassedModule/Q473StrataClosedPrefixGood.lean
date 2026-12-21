import AtlasStrat23ConsGood
import AtlasStrat23FibreLE
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem chartPrefixGood24 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g)) : Good (chartFamily (q :: E) g) := by
  have good := closedConsFibre E q g p
  obtain ⟨⟨A,r,d,bd,fd⟩,e,ha⟩ := p
  change A = chartFamily E g at e
  subst A
  let G := chartFamily E g
  let C := chartFamily (q :: E) g
  have subI : chartIdeal E g ≤ chartIdeal (q :: E) g := by
    apply Ideal.span_mono
    apply Set.insert_subset_insert
    exact Set.image_mono (fun x hx => List.mem_cons.mpr (Or.inr hx))
  let j : C.X ⟶ G.X := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor subI))
  have surj : Function.Surjective (Ideal.Quotient.factor subI) := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩
  haveI : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.factor subI)) surj
  let u (L : List (MvPolynomial (B ⊕ T) K)) :=
    ((Ideal.Quotient.mkₐ K (chartIdeal L g)).comp
      (rename (fun b : B => some (Sum.inl b)))).toRingHom
  have sq : j ≫ G.π = C.π := by
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor subI)) ≫
      Spec.map (CommRingCat.ofHom (u E)) = Spec.map (CommRingCat.ofHom (u (q :: E)))
    rw [← Spec.map_comp]
    rfl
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
      exact j.isClosedEmbedding.isEmbedding.isInducing.comp
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    exact lt_of_le_of_lt emb.topologicalKrullDim_le (fd b (sub hb))
  refine ⟨⟨C,r,d,lt_of_le_of_lt (inheritDim sub) bd,childFd⟩,rfl,
    ⟨good,ha.t,ft,?_,ha.compactBase,finiteClosed (X := C.B) C.base isClosed_closure,
      finiteClosed (X := C.X) C.total isClosed_univ,dim⟩⟩
  exact inferInstanceAs (CompactSpace (PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal (q :: E) g)))

#print axioms chartPrefixGood24
end Q473Plus.Effect.FiniteProof.Strat23Support

