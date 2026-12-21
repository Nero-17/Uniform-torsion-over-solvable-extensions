import Q473StrataTestedPrincipal
import Q473StrataTreeRank
open Q473Plus.Effect.FiniteProof.Payload.GeometricFamily
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22 CategoryTheory
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem testedPathSmaller21 {K B T : Type} [Field K] [Encodable K] [DecidableEq K]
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
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        ∃ b : Smaller Ranked.rank a,
          b.val.family = chartFamily (rename Sum.inl s :: E) g ∧ AtlasLocal b.val) := by
  intro a U V
  obtain ⟨η, s, _, mem, sub, _⟩ :=
    testedPathPrincipal21 E g root A x n i ok ha e dense ⟨a, e, ha⟩
  exact ⟨η, chartProjectionSmaller21 E g V (by
    have imageOpen : ∀ (F G : GeometricFamily K) (eq : F = G) (W : Set ↥F.B),
        IsOpen W → IsOpen (Eq.mp (congrArg (fun H : GeometricFamily K => Set ↥H.B) eq) W) := by
      rintro F G rfl W h
      exact h
    exact imageOpen a.family (chartFamily E g) e U (exceptionActualOpen root A x n i ok ha).1)
    η (sub mem) a e ha⟩
#print axioms testedPathSmaller21
end Q473Plus.Effect.FiniteProof.Strat23Support
