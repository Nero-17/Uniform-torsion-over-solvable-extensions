import Audit06Join
import MetricSharpFixed
import MetricRankLocal
import MetricSharpGram
import MetricUntwist
import Q473Plus.Effect.HomologyMetric
import Q473Plus.Effect.RatEmbed
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 4000000
namespace Q473Plus.Effect.RankTables
open Matrix
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety CornerTransport
open Q473.Polar Coleman Module
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

    {R Y : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] [StarRing R] [Finite Y]
theorem audit06_disc_of_comparison {T : Type} [AddCommGroup T]
    (r : ↥(groundOrder A) →+* Module.End ℤ T)
    (b : T ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ))
    (hm : 0 < A.dim)
    (L : Subring R) (e : ↥(groundOrder A) ≃+* ↥L)
    (hs : ∀ z ∈ L, star z ∈ L)
    (count : ℕ → ℕ → ℕ) {d : ℕ} (hcard : Nat.card Y ≤ count A.dim d)
    (f : R →ₐ[ℚ] Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)
    (inj : Function.Injective f) (adj : ∀ x, f (star x) = (f x)ᴴ)
    (change : (Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)ˣ)
    (changeBasis : ∀ x, change.val * (Int.castRingHom ℝ).mapMatrix (matrixAction r b x) =
      f (e x).val * change.val)
    (tr : L →+ ℤ) (restriction : ∀ x : L, (f x.val).trace = (tr x : ℝ)) :
    letI := NormedRing.induced R _ f inj
    letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
    ∀ (point : L → PolarPrime (Coleman.primeCutoff (count A.dim d)) → Y),
    ( ∀ z : L, ∀ s t : PolarPrime (Coleman.primeCutoff (count A.dim d)), point z s = point z t →
      ∃ f : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, f x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x)) →
    ∀ basis : Basis (Fin (finrank ℤ L.toAddSubgroup)) ℤ L,
      (Matrix.of fun i j => tr (basis i * basis j)).det.natAbs ≤ delta A.dim (count A.dim d) := by
  have faithful : Function.Injective r := by
    intro x y h
    have same : matrixAction r b x = matrixAction r b y := by
      exact congrArg (fun u : Module.End ℤ T =>
        LinearMap.toMatrix' (b.toLinearMap.comp (u.comp b.symm.toLinearMap))) h
    have heq : f (e x).val * change.val = f (e y).val * change.val := by
      rw [← changeBasis, ← changeBasis, same]
    apply e.injective
    apply Subtype.ext
    apply inj
    have hc := congrArg (fun M => M * (↑(change⁻¹) : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)) heq
    simpa only [mul_assoc, Units.mul_inv, mul_one] using hc
  exact audit06_homology_disc r b faithful hm L e hs count hcard f inj adj tr restriction
end Q473Plus.Effect.RankTables


