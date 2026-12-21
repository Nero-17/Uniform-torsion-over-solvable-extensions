import Lift72
import EmptyLeast72
open Topology TopologicalSpace
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked AlgebraicGeometry MvPolynomial Strat22 CategoryTheory
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem testedPathPositiveRanks75 {K B T : Type} [Field K] [Encodable K] [DecidableEq K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ) (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x))
    (e : (pathFamily root A x).family = chartFamily E g)
    (dense : Dense (chartFamily E g).base) :
    let a := pathFamily root A x
    let U := inv (a.family.powers.q 0) ⁻¹' (atlasStage A a n i).V 0
    let V := Eq.mp (congrArg (fun F : GeometricFamily K => Set ↥F.B) e) U
    ∃ η : (chartFamily E g).X, ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V ∧
      (∃ b : Smaller Ranked.rank a,
          b.val.family = chartFamily (rename Sum.inl s :: E) g ∧ AtlasLocal b.val) ∧
      ∀ b : MvPolynomial (B ⊕ T) K,
        let G := chartFamily E g
        let C := chartFamily (b :: E) (rename Sum.inl s * g)
        Good (chartFamily (rename Sum.inl s :: b :: E) g) ∧ Good C ∧ 0 < (Strat22.size G).1 ∧ (
          (∀ y : C.X, ∃ u ∈ G.base,
            let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {u}))
            let D := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π y}))
            NoetherianSpace F ∧ ∃ W : Set F, IsOpen W ∧
              (∀ Z ∈ irreducibleComponents F,
                (Strat22.size G).1.pred ≤ topologicalKrullDim ↥Z → (Z ∩ W).Nonempty) ∧
              ∃ f : D → ↥(Wᶜ : Set F), IsInducing f) →
          Prod.Lex (· < ·) (· < ·) (Strat22.size C) (Strat22.size G)) := by
  intro a U V
  obtain ⟨η,s,nz,mem,sub,outer,inner⟩ :=
    testedPathComponentRanks72 E g root A x n i ok ha e dense
  have p : Good (chartFamily E g) := ⟨a,e,ha⟩
  have hr : 0 < (Strat22.size (chartFamily E g)).1 := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hb : (chartFamily E g).π η ∈ (chartFamily E g).base :=
      subset_closure (show (chartFamily E g).π η ∈ Set.range (chartFamily E g).π from ⟨η,rfl⟩)
    have empty := (Strat22.leastZeroIffEmpty72 p).mp hz _ hb
    exact empty.false ⟨⟨η,rfl⟩, Set.mem_univ _⟩
  refine ⟨η,s,nz,mem,sub,outer,?_⟩
  intro b G C
  have closed := chartPrefixGood24 (b :: E) (rename Sum.inl s) g
    (chartPrefixGood24 E b g p)
  exact ⟨closed,(inner b).1,hr,(inner b).2 hr⟩

#print axioms testedPathPositiveRanks75
end Q473Plus.Effect.FiniteProof.Strat23Support

