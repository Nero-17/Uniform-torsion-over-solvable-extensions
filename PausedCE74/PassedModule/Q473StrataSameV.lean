import Q473StrataSameU
import Q473StrataExceptionActualOpen
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem testedPathFiniteCover21 {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (root : Ranked K) (A : ∀ b : Ranked K, ∀ n, Option (SeedAtlas b n))
    (x : BranchPath) (n i : ℕ) (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x)) [IsIntegral (pathFamily root A x).family.B]

    (dense : Dense (pathFamily root A x).family.base) :
    let a := pathFamily root A x
    let s := atlasStage A a n i
    let c := pathFamily root A (descendPath x n i none)
    c.family = a.family.closedRebase
        (a.residualBase s.V ((atlasStage_sound A a n i ok).op 0 (Nat.zero_le n)).1) ∧
    AtlasLocal c ∧ c.r = a.r ∧ c.d = a.d.pred ∧ c.d < a.d ∧
    ∃ S : Finset a.family.B.Opens,
      (∀ U ∈ S, IsAffineOpen U ∧ U ≤ testedBaseOpen21 a A n i ok ∧ IsIntegral U ∧
        IsOpenImmersion (pullback.snd U.ι a.family.π) ∧
        ∃ b : Ranked K, b.family = a.family.rebase U.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b) ∧
      (∀ y : a.family.B, inv (a.family.powers.q 0) y ∈ s.V 0 ↔ ∃ U ∈ S, y ∈ U) := by
  classical
  intro a s c
  letI : LocallyOfFiniteType a.family.t := ha.t
  letI : CompactSpace a.family.B := ha.compactBase
  letI : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  letI : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  obtain ⟨ec,hc,hr,hd,lt,cover⟩ := testedPathFullCover21 root A x n i ok ha dense
  refine ⟨ec,hc,hr,hd,lt,?_⟩
  let W := testedBaseOpen21 a A n i ok
  let I := {U : a.family.B.Opens // IsAffineOpen U ∧ U ≤ W ∧ IsIntegral U ∧
    IsOpenImmersion (pullback.snd U.ι a.family.π) ∧
    ∃ b : Ranked K, b.family = a.family.rebase U.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b}
  have inc : (W : Set ↥a.family.B) ⊆ ⋃ j : I, (j.val : Set ↥a.family.B) := by
    intro y hy
    obtain ⟨U,mem,good⟩ := (cover y).resolve_left (fun hn => hn hy)
    exact Set.mem_iUnion.mpr ⟨⟨U,good⟩,mem⟩
  have compact : IsCompact (W : Set ↥a.family.B) := TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨t,ht⟩ := compact.elim_finite_subcover (fun j : I => (j.val : Set ↥a.family.B))
    (fun j => j.val.isOpen) inc
  refine ⟨t.image (fun j : I => j.val),?_,?_⟩
  · intro U hU
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hU
    exact j.property
  · intro y
    constructor
    · intro hy
      obtain ⟨j,hj,mem⟩ := Set.mem_iUnion₂.mp (ht hy)
      exact ⟨j.val,Finset.mem_image.mpr ⟨j,hj,rfl⟩,mem⟩
    · rintro ⟨U,hU,mem⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hU
      exact j.property.2.1 mem
#print axioms testedPathFiniteCover21
end Q473Plus.Effect.FiniteProof


