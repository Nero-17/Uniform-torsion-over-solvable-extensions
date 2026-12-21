import Q473StrataClosedPrefixGood
import Q473StrataTestedPrincipal
import Q473StrataTreeRank

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22 CategoryTheory
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem testedPathClosedSmaller21 {K B T : Type} [Field K] [Encodable K] [DecidableEq K]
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
      
        ∃ b : Smaller Ranked.rank a,
          b.val.family = chartFamily (rename Sum.inl s :: E) g ∧ AtlasLocal b.val := by
  intro a U V
  have p : Good (chartFamily E g) := ⟨a, e, ha⟩
  obtain ⟨η, s, nz, mem, sub, drop⟩ := testedPathPrincipal21 E g root A x n i ok ha e dense p
  have transportEq : ∀ (F H : GeometricFamily K) (h : F = H) (W : Set ↥F.B),
      (h ▸ W : Set ↥H.B) = Eq.mp (congrArg (fun Z : GeometricFamily K => Set ↥Z.B) h) W := by
    rintro F H rfl W
    rfl
  have hs : (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V := by
    unfold V
    rw [← transportEq a.family (chartFamily E g) e U]
    exact sub
  refine ⟨η, s, nz, mem, hs, ?_⟩
  have c := chartPrefixGood24 E (rename Sum.inl s) g p
  obtain ⟨b,eb,t,eq⟩ := Strat22.attained c
  obtain ⟨i,j⟩ := Strat22.least a e ha
  have smallerRank : Prod.Lex (· < ·) (· < ·) b.rank a.rank := by
    rw [eq]
    exact rankDrops (le_trans (selectedPrefixImmersion21 E g s p c).1 i)
      (lt_of_lt_of_le (drop c) j)
  exact ⟨⟨b,smallerRank⟩,eb,t⟩

#print axioms testedPathClosedSmaller21
end Q473Plus.Effect.FiniteProof.Strat23Support



