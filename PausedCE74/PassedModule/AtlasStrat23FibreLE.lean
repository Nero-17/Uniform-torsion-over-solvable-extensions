import AtlasStrat23ClosedFibre

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K B T : Type} [Field K]

theorem minimumFibreDim {G : GeometricFamily K} (h : Good G) :
    ∀ b ∈ G.base, topologicalKrullDim
      ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) < (size G).1 := by
  obtain ⟨⟨A,r,d,bd,fd⟩,e,t,p⟩ := attained h
  change A = G at e
  subst A
  have er : r = (size G).1 := congrArg Prod.fst p
  rw [← er]
  exact fd

theorem childFibreLE (E H : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (h : Good (chartFamily (E ++ H) g)) (hp : Good (chartFamily E g)) :
    (size (chartFamily (E ++ H) g)).1 ≤ (size (chartFamily E g)).1 := by
  let G := chartFamily E g
  let C := chartFamily (E ++ H) g
  let j : C.X ⟶ G.X := cutMap E H g
  haveI : IsClosedImmersion j := cutMapClosed E H g
  obtain ⟨_,_,sub⟩ := chart_closed_cut E H g
  apply leastFibreBound h
  intro b hb
  let f : ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {b})) →
      ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) :=
    fun y => ⟨⟨j y.val.val, by
      change G.π (j y.val.val) = b
      have sq : j ≫ G.π = C.π := cutMapSquare E H g
      rw [← Scheme.Hom.comp_apply, sq]
      exact y.val.property⟩, Set.mem_univ _⟩
  have emb : IsInducing f := by
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    exact j.isClosedEmbedding.isEmbedding.isInducing.comp
      (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  exact lt_of_le_of_lt emb.topologicalKrullDim_le (minimumFibreDim hp b (sub hb))

#print axioms childFibreLE
end Q473Plus.Effect.FiniteProof.Strat23Support
