import ExactJoinFirst19Word
namespace Q473Plus
open Surface
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

theorem leading_words_given_reduced_fraction
    (analytic : GeometricUniformisation) (quotients : HasFiniteQuotients)
    (poincare : PoincareDecomposition) (full : FullSymplecticExistence)
    (p : ℕ) [Fact p.Prime]

    {w : ℕ → ℕ} {q : ℕ} (bits : ∀ i, w i ≤ 1)
    (period : ∀ i, w (i + q) = w i) (hq : 0 < q) {u n : ℕ}
    (cop : Nat.Coprime u n) (changes : ∃ i j, w i ≠ w j) (hn : 0 < n)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) :
    ∃ A : AbelianVariety ℚ, A.dim = n ∧ ∀ r : ℕ, 30*n ≤ r → r % n = u →
    ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
      ∃ (_ : NumberField ↥E) (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) := by


  obtain ⟨hu,hun⟩ := reduced_bounds bits period hq changes hn frac
  exact leading_periodic_words_at_fraction analytic quotients poincare full p bits period hq cop hu hun frac
end Q473Plus
