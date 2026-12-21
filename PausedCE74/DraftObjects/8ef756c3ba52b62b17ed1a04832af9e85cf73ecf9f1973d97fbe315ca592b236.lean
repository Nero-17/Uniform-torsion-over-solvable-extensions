import Q473StrataOpenTransfer86
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

theorem chartLeastFromGood88 {K : Type} [Field K] (G : GeometricFamily K)
    (h : Good G) (r d : ℕ)
    (bd : topologicalKrullDim ↥G.base < d)
    (fd : ∀ b ∈ G.base, topologicalKrullDim ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) < r)
    (dim : topologicalKrullDim ↥(closure G.base) < d) :
    (size G).1 ≤ r ∧ (size G).2 ≤ d := by
  obtain ⟨⟨A,_,_,_,_⟩,e,t⟩ := h
  change A = G at e
  subst A
  exact Strat22.least ⟨G,r,d,bd,fd⟩ rfl
    ⟨t.good,t.t,t.π,t.compact,t.compactBase,t.base,t.total,dim⟩

theorem chartOpenBound85 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (u g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E u).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E u).π) :
    ∀ w : Ranked K, w.family = chartFamily E g → AtlasLocal w →
    (size (chartFamily E u)).1 ≤ w.r ∧
    (size (chartFamily E u)).2 ≤ w.d := by
  have good := chartOpenTransfer78 E u g p j sq
  rintro ⟨A,r,d,bd,fd⟩ e ha
  change A = chartFamily E g at e
  subst A
  let G := chartFamily E g
  let C := chartFamily E u
  have sub : C.base ⊆ G.base := by
    change closure (Set.range C.π) ⊆ closure (Set.range G.π)
    apply closure_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨j x,congrArg (fun t : C.X ⟶ G.B => t x) sq⟩
  have inheritDim {X : Type} [TopologicalSpace X] {S T : Set X} (inc : S ⊆ T) :
      topologicalKrullDim ↥S ≤ topologicalKrullDim ↥T := by
    let i : ↥S → ↥T := Set.inclusion inc
    have hi : IsInducing i := by
      apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
      exact IsInducing.subtypeVal
    exact hi.topologicalKrullDim_le
  have dim := lt_of_le_of_lt (inheritDim (closure_mono sub)) ha.dim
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
  exact chartLeastFromGood88 C good r d (lt_of_le_of_lt (inheritDim sub) bd) childFd dim

#print axioms chartOpenBound85
end Q473Plus.Effect.FiniteProof.Strat23Support
