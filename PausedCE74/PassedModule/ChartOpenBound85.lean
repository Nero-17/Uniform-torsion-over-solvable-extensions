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

theorem rankCompare91 {K : Type} [Field K] (G C : GeometricFamily K)
    (good : Good C)
    (base : topologicalKrullDim ↥C.base ≤ topologicalKrullDim ↥G.base)
    (closed : topologicalKrullDim ↥(closure C.base) ≤ topologicalKrullDim ↥(closure G.base))
    (fibre : ∀ b ∈ C.base, ∃ y ∈ G.base,
      topologicalKrullDim ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {b})) ≤
      topologicalKrullDim ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {y}))) :
    ∀ w : Ranked K, w.family = G → AtlasLocal w →
    (size C).1 ≤ w.r ∧ (size C).2 ≤ w.d := by
  rintro ⟨A,r,d,bd,fd⟩ e ha
  change A = G at e
  subst A
  refine chartLeastFromGood88 C good r d (lt_of_le_of_lt base bd) ?_
    (lt_of_le_of_lt closed ha.dim)
  intro b hb
  obtain ⟨y,hy,le⟩ := fibre b hb
  exact lt_of_le_of_lt le (fd y hy)

theorem fibreCompare91 {X Y B : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B)
    (j : X ⟶ Y) [IsOpenImmersion j] (sq : j ≫ q = p) (b : B)
    (S : Set ↥X) (T : Set ↥Y) (ht : ∀ x, j x ∈ T) :
    topologicalKrullDim ↥(Subtype.val ⁻¹' S : Set ↥(p ⁻¹' {b})) ≤
    topologicalKrullDim ↥(Subtype.val ⁻¹' T : Set ↥(q ⁻¹' {b})) := by
    let f : ↥(Subtype.val ⁻¹' S : Set ↥(p ⁻¹' {b})) →
        ↥(Subtype.val ⁻¹' T : Set ↥(q ⁻¹' {b})) :=
      fun y => ⟨⟨j y.val.val, by
        change q (j y.val.val) = b
        rw [← Scheme.Hom.comp_apply, sq]
        exact y.val.property⟩, ht _⟩
    have emb : IsInducing f := by
      apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
      apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
      exact j.isOpenEmbedding.isEmbedding.isInducing.comp
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    exact emb.topologicalKrullDim_le

theorem wholeCompare93 {K : Type} [Field K] {X Y B : Scheme.{0}}
    (p : X ⟶ B) (q : Y ⟶ B) (t : B ⟶ Spec (CommRingCat.of K))
    (j : X ⟶ Y) [IsOpenImmersion j] (sq : j ≫ q = p) :
    let G : GeometricFamily K := ⟨Y,B,q,t,closure (Set.range q),Set.univ⟩
    let C : GeometricFamily K := ⟨X,B,p,t,closure (Set.range p),Set.univ⟩
    Good C → ∀ w : Ranked K, w.family = G → AtlasLocal w →
      (size C).1 ≤ w.r ∧ (size C).2 ≤ w.d := by
  intro G C good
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
  refine rankCompare91 G C good (inheritDim sub) (inheritDim (closure_mono sub)) ?_
  intro b hb
  exact ⟨b,sub hb,fibreCompare91 C.π G.π j sq b C.total G.total (fun _ => Set.mem_univ _)⟩

theorem chartOpenBound85 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (u g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E u).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E u).π) :
    ∀ w : Ranked K, w.family = chartFamily E g → AtlasLocal w →
    (size (chartFamily E u)).1 ≤ w.r ∧
    (size (chartFamily E u)).2 ≤ w.d := by
  have good := chartOpenTransfer78 E u g p j sq
  exact wholeCompare93 (chartFamily E u).π (chartFamily E g).π (chartFamily E g).t j sq good

#print axioms chartOpenBound85
end Q473Plus.Effect.FiniteProof.Strat23Support
