import Q473StrataSameS
import Q473StrataExceptionActualOpen
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem testedPathFullCover21 {K : Type} [Field K] [Encodable K] [DecidableEq K]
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
    ∀ y : a.family.B, inv (a.family.powers.q 0) y ∉ s.V 0 ∨
      ∃ U : a.family.B.Opens, y ∈ U ∧ IsAffineOpen U ∧ U ≤ testedBaseOpen21 a A n i ok ∧
        IsIntegral U ∧ IsOpenImmersion (pullback.snd U.ι a.family.π) ∧
        ∃ b : Ranked K, b.family = a.family.rebase U.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b := by
  intro a s c
  obtain ⟨_,⟨z,hz⟩,ec,hc,hr,hd⟩ := exceptionActualOpen root A x n i ok ha
  have lt := (testedAffineRefinement21 a A n i ok ha dense z hz).1
  refine ⟨ec,hc,hr,hd,hd.trans_lt lt,?_⟩
  intro y
  by_cases hy : inv (a.family.powers.q 0) y ∈ s.V 0
  · obtain ⟨_,U,mem,aff,sub,_,integral,imm,branch⟩ := testedAffineRefinement21 a A n i ok ha dense y hy
    exact Or.inr ⟨U,mem,aff,sub,integral,imm,branch⟩
  · exact Or.inl hy
#print axioms testedPathFullCover21
end Q473Plus.Effect.FiniteProof
