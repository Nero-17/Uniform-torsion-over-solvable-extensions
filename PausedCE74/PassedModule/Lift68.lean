import Q473StrataActualInner
import Q473StrataTestedClosedSmaller
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked AlgebraicGeometry MvPolynomial Strat22 CategoryTheory
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem testedPathBothChildren68 {K B T : Type} [Field K] [Encodable K] [DecidableEq K]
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
      ∀ b : MvPolynomial (B ⊕ T) K, Good (chartFamily (b :: E) (rename Sum.inl s * g)) := by
  intro a U V
  have p : Good (chartFamily E g) := ⟨a,e,ha⟩
  obtain ⟨η,s,nz,mem,sub,child⟩ := testedPathClosedSmaller21 E g root A x n i ok ha e dense
  exact ⟨η,s,nz,mem,sub,child,fun b => chartActualInnerGood24 E b (rename Sum.inl s) g p⟩

#print axioms testedPathBothChildren68
end Q473Plus.Effect.FiniteProof.Strat23Support
