import Lift89
open Topology TopologicalSpace
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked AlgebraicGeometry MvPolynomial Strat22 CategoryTheory
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem testedPathRestrictedRanks92 {K B T : Type} [Field K] [Encodable K] [DecidableEq K]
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
          (∀ y : G.X, G.π y ∈ V →
            let F := ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {G.π y}))
            NoetherianSpace F ∧ ∀ Z ∈ irreducibleComponents F,
              (Strat22.size G).1.pred ≤ topologicalKrullDim ↥Z →
              ∃ z ∈ Z, z.val.val ∈ PrimeSpectrum.basicOpen
                (Ideal.Quotient.mk (chartIdeal E g) (rename some b))) →
          Prod.Lex (· < ·) (· < ·) (Strat22.size C) (Strat22.size G)) := by
  intro a U V
  obtain ⟨η,s,nz,mem,sub,outer,inner⟩ :=
    testedPathActualRanks89 E g root A x n i ok ha e dense
  refine ⟨η,s,nz,mem,sub,outer,?_⟩
  intro b G C
  obtain ⟨closed,opened,hr,drop⟩ := inner b
  refine ⟨closed,opened,hr,?_⟩
  intro hits
  apply drop
  intro y hy
  apply hits y
  apply sub
  change Ideal.Quotient.mk (chartIdeal E g)
    (rename (fun i : B => some (Sum.inl i)) s) ∉ y.asIdeal
  change Ideal.Quotient.mk (chartIdeal E g)
    (rename some (rename Sum.inl s)) ∉ y.asIdeal at hy
  simpa only [MvPolynomial.rename_rename, Function.comp_def] using hy

#print axioms testedPathRestrictedRanks92
end Q473Plus.Effect.FiniteProof.Strat23Support
