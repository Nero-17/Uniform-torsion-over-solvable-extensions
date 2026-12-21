import Q473StrataSupportPrincipal
import Q473StrataExceptionActualOpen

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial Strat22 CategoryTheory
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem testedPathPrincipal21 {K B T : Type} [Field K] [Encodable K] [DecidableEq K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    [IsDomain (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g)]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (x : BranchPath) (n i : ℕ) (ok : atlasTest A (pathFamily root A x) n i = true)
    (ha : AtlasLocal (pathFamily root A x))
    (e : (pathFamily root A x).family = chartFamily E g)
    (dense : Dense (chartFamily E g).base) (p : Good (chartFamily E g)) :
    let a := pathFamily root A x
    let U := inv (a.family.powers.q 0) ⁻¹' (atlasStage A a n i).V 0
    let V := (e ▸ U : Set ↥(chartFamily E g).B)
    ∃ η : (chartFamily E g).X, ∃ s : MvPolynomial B K,
      Ideal.Quotient.mk (chartIdeal E g)
        (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (chartFamily E g).π η ∈ PrimeSpectrum.basicOpen s ∧
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum (MvPolynomial B K))) ⊆ V ∧
      (Good (chartFamily (rename Sum.inl s :: E) g) →
        (Strat22.size (chartFamily (rename Sum.inl s :: E) g)).2 <
        (Strat22.size (chartFamily E g)).2) := by
  intro a U V
  obtain ⟨op, ne, _⟩ := exceptionActualOpen root A x n i ok ha
  have transport : ∀ (F G : GeometricFamily K) (eq : F = G) (W : Set ↥F.B),
      IsOpen W → W.Nonempty → IsOpen (eq ▸ W : Set ↥G.B) ∧
        (eq ▸ W : Set ↥G.B).Nonempty := by
    rintro F G rfl W h k
    exact ⟨h, k⟩
  obtain ⟨ov, nv⟩ := transport a.family (chartFamily E g) e U op ne
  obtain ⟨b, hb, hs⟩ := dense.inter_open_nonempty V ov nv
  exact chartPrincipalDropOfSupport21 E g V ov b hb hs p

#print axioms testedPathPrincipal21
end Q473Plus.Effect.FiniteProof.Strat23Support
