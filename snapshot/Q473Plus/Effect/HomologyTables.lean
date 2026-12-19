import Q473Plus.Effect.HomologyMetric
import Q473Plus.Effect.RatEmbed
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1400000
namespace Q473Plus.Effect.RankTables
open Matrix
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety CornerTransport
open Q473.Polar Coleman Module
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

    {R Y : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] [StarRing R] [Finite Y]
theorem homology_tables (comparison : IntegralComparison) (hm : 0 < A.dim)
    (L : Subring R) (e : ↥(groundOrder A) ≃+* ↥L)
    (hs : ∀ z ∈ L, star z ∈ L)
    (count : ℕ → ℕ → ℕ) {d : ℕ} (hcard : Nat.card Y ≤ count A.dim d)
    (f : R →ₐ[ℚ] Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)
    (inj : Function.Injective f) (adj : ∀ x, f (star x) = (f x)ᴴ)
    (tr : L →+ ℤ) (restriction : ∀ x : L, (f x.val).trace = (tr x : ℝ)) :
    letI := NormedRing.induced R _ f inj
    letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
    ∀ (point : L → PolarPrime (Coleman.primeCutoff (count A.dim d)) → Y),
    ( ∀ z : L, ∀ s t : PolarPrime (Coleman.primeCutoff (count A.dim d)), point z s = point z t →
      ∃ f : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, f x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x)) →
    ∃ k ≤ 4*A.dim^2, ∃ D : Coordinates (1 : groundOrder A) k,
      regularCoefficients D ∈ metricTables count A.dim d k := by

  letI := NormedRing.induced R _ f inj
  letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
  intro point polar
  obtain ⟨inv,sq,degree⟩ := homology_metric f inj adj
  let T := homologyTrace f
  obtain ⟨u,hu⟩ := rational_isometric_embedding (realRosati T) (realRosati_symm T inv)
    (fun x => (sq x).symm)
  have integer := (rosati_data L hs T inv sq tr restriction).1
  exact rosati_metric_tables comparison hm L e hs count hcard T inv sq tr restriction degree
    (fourEmbedding u) (four_norm u hu)
    (discrete_of_integer_energy _ integer _ (four_norm u hu)) point polar
end Q473Plus.Effect.RankTables
