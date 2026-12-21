import Q473StrataSameR
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem testedAffineRefinement21 {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (a : Ranked K) (A : ∀ b : Ranked K, ∀ n, Option (SeedAtlas b n))
    (n i : ℕ) (ok : atlasTest A a n i = true)
    (ha : AtlasLocal a) [IsIntegral a.family.B] (dense : Dense a.family.base)
    (y : a.family.B) (hy : y ∈ testedBaseOpen21 a A n i ok) :
    a.d.pred < a.d ∧ ∃ U : a.family.B.Opens, y ∈ U ∧ IsAffineOpen U ∧
      U ≤ testedBaseOpen21 a A n i ok ∧
      (∀ z ∈ U, inv (a.family.powers.q 0) z ∈ (atlasStage A a n i).V 0) ∧
      IsIntegral U ∧ IsOpenImmersion (pullback.snd U.ι a.family.π) ∧
      ∃ b : Ranked K, b.family = a.family.rebase U.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b := by
  have h := ha.dim
  rw [dense.closure_eq] at h
  let f : a.family.B → ↥(Set.univ : Set ↥a.family.B) := fun x => ⟨x,Set.mem_univ _⟩
  have emb : Topology.IsInducing f := by
    apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
    exact Topology.IsInducing.id
  have hd : topologicalKrullDim a.family.B < a.d :=
    lt_of_le_of_lt emb.topologicalKrullDim_le h
  have nonneg : 0 ≤ topologicalKrullDim a.family.B := by
    unfold topologicalKrullDim
    letI : Nonempty (IrreducibleCloseds ↥a.family.B) :=
      ⟨⟨Set.univ,⟨Set.univ_nonempty,PreirreducibleSpace.isPreirreducible_univ⟩,isClosed_univ⟩⟩
    exact Order.krullDim_nonneg
  have pos : 0 < a.d := by exact_mod_cast lt_of_le_of_lt nonneg hd
  obtain ⟨_,⟨U,aff,rfl⟩,mem,sub⟩ := a.family.B.isBasis_affineOpens.exists_subset_of_mem_open
    hy (testedBaseOpen21 a A n i ok).isOpen
  letI : Nonempty U := ⟨⟨y,mem⟩⟩
  obtain ⟨b,e,hr,hd',hb⟩ := atlasBaseOpen a ha U aff
  exact ⟨Nat.pred_lt pos.ne',U,mem,aff,sub,fun z hz => sub hz,inferInstance,
    inferInstance,b,e,hr,hd',hb.toLocal⟩

#print axioms testedAffineRefinement21
end Q473Plus.Effect.FiniteProof

