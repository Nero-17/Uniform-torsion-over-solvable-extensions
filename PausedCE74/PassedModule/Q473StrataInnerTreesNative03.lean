import StrataInnerChildrenNative01
open Topology TopologicalSpace
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked AlgebraicGeometry MvPolynomial Strat22 CategoryTheory
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem testedPathInnerTreesNative03 {K B T : Type} [Field K] [Encodable K] [DecidableEq K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ) (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x))
    (e : (pathFamily root A x).family = chartFamily E g)
    (dense : Dense (chartFamily E g).base)
    (ih : ∀ c : Smaller Ranked.rank (pathFamily root A x), AtlasLocal c.val → ∃ m, Tree c.val m) :
    let a := pathFamily root A x
    let U := inv (a.family.powers.q 0) ⁻¹' (atlasStage A a n i).V 0
    let V := Eq.mp (congrArg (fun F : GeometricFamily K => Set ↥F.B) e) U
    ∀ W : Set (PrimeSpectrum (MvPolynomial B K)), IsOpen W → W.Nonempty → W ⊆ V → ∃ η : (chartFamily E g).X, ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ W ∩ V ∧
      (∃ b : Smaller Ranked.rank a,
          b.val.family = chartFamily (rename Sum.inl s :: E) g ∧ AtlasLocal b.val ∧ ∃ m, Tree b.val m) ∧
      ∀ b : MvPolynomial (B ⊕ T) K,
        let G := chartFamily E g
        let C := chartFamily (b :: E) (rename Sum.inl s * g)
        Good (chartFamily (rename Sum.inl s :: b :: E) g) ∧ Good C ∧ 0 < (Strat22.size G).1 ∧ (
          (∀ y : G.X, G.π y ∈ W →
            let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {G.π y}))
            NoetherianSpace F ∧ ∀ Z ∈ irreducibleComponents F,
              (Strat22.size G).1.pred ≤ topologicalKrullDim ↥Z →
              ∃ z ∈ Z, IsGenericPoint z Z ∧ z.val.val ∈ PrimeSpectrum.basicOpen
                (Ideal.Quotient.mk (chartIdeal E g) (rename some b))) →
          ∃ child : Smaller Ranked.rank a, child.val.family = C ∧ AtlasLocal child.val ∧ child.val.rank = Strat22.size C ∧ ∃ m, Tree child.val m) := by
  intro a U V W op ne inside
  obtain ⟨η,s,nz,mem,sub,⟨c,ec,hc⟩,allInner⟩ :=
    testedPathInnerChildrenNative01 E g root A x n i ok ha e dense W op ne inside
  refine ⟨η,s,nz,mem,sub,⟨c,ec,hc,ih c hc⟩,?_⟩
  intro b G C
  obtain ⟨outer,good,hr,drop⟩ := allInner b
  refine ⟨outer,good,hr,?_⟩
  intro gen
  have hits : ∀ y : G.X, G.π y ∈ W →
      let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {G.π y}))
      NoetherianSpace F ∧ ∀ Z ∈ irreducibleComponents F,
        (Strat22.size G).1.pred ≤ topologicalKrullDim ↥Z →
        ∃ z ∈ Z, z.val.val ∈ PrimeSpectrum.basicOpen
          (Ideal.Quotient.mk (chartIdeal E g) (rename some b)) := by
    intro y hy F
    obtain ⟨noeth,loc⟩ := gen y hy
    refine ⟨noeth,?_⟩
    intro Z hZ hd
    obtain ⟨z,hz,_,nonzero⟩ := loc Z hZ hd
    exact ⟨z,hz,nonzero⟩
  obtain ⟨child,eq,localChild,rk⟩ := drop hits
  exact ⟨child,eq,localChild,rk,ih child localChild⟩
end Q473Plus.Effect.FiniteProof.Strat23Support
