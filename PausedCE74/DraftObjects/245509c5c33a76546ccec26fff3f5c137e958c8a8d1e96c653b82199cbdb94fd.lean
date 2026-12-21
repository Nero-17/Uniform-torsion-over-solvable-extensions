import Q473StrataActualInner
import Q473StrataInterfacesSingle
import Q473StrataTreeRank
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

theorem chartOpenRank76 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (u g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E u).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E u).π) :
    (size (chartFamily E u)).1 ≤ (size (chartFamily E g)).1 ∧
    (size (chartFamily E u)).2 ≤ (size (chartFamily E g)).2 := by
  have good := chartOpenFibre78 E u g p j sq
  obtain ⟨⟨A,r,d,bd,fd⟩,e,ha,eq⟩ := Strat22.attained p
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
  let ranked : Ranked K := ⟨C,r,d,lt_of_le_of_lt (inheritDim sub) bd,childFd⟩
  have localChart : AtlasLocal ranked := by
    refine ⟨good,ha.t,ft,?_,ha.compactBase,finiteClosed (X := C.B) C.base isClosed_closure,
      finiteClosed (X := C.X) C.total isClosed_univ,dim⟩
    exact inferInstanceAs (CompactSpace (PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E u)))


  have minimal := Strat22.least (G := C) ranked rfl localChart
  change (r,d) = size (chartFamily E g) at eq
  exact ⟨le_trans minimal.1 (congrArg Prod.fst eq).le,
    le_trans minimal.2 (congrArg Prod.snd eq).le⟩

theorem chartExteriorRank76 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g b : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (s : MvPolynomial B K)
    (nz : Ideal.Quotient.mk (chartIdeal E g)
      (rename (fun i : B => some (Sum.inl i)) s) ≠ 0)
    (p : Good (chartFamily E g)) :
    Prod.Lex (· < ·) (· < ·) (size (chartFamily (rename Sum.inl s :: E) (b*g)))
      (size (chartFamily E g)) := by
  let L := rename (Sum.inl : B → B ⊕ T) s :: E
  have c := chartPrefixGood24 E (rename Sum.inl s) g p
  letI := chartOpenImmersion24 L b g
  obtain ⟨r,d⟩ := chartOpenRank76 L (b*g) g c _ (chartOpenMapSquare24 L b g)
  exact rankDrops (le_trans r (selectedPrefixImmersion21 E g s p c).1)
    (lt_of_le_of_lt d (chart_selected_single_prefix_drop21 E g s nz p c))

#print axioms chartExteriorRank76
end Q473Plus.Effect.FiniteProof.Strat23Support
