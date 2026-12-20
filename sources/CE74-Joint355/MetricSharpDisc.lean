import MetricSharpFrame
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
theorem sharp_homology_disc (rankData : Module.Free ℤ ↥(groundOrder A) ∧ Module.Finite ℤ ↥(groundOrder A) ∧ Module.finrank ℤ ↥(groundOrder A) ≤ (2*A.dim)^2) (hm : 0 < A.dim)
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
    ∀ basis : Basis (Fin (finrank ℤ L.toAddSubgroup)) ℤ L,
      (Matrix.of fun i j => tr (basis i * basis j)).det.natAbs ≤ delta A.dim (count A.dim d) := by
  intro point polar basis
  obtain ⟨free,finite,bound⟩ := rankData
  letI := NormedRing.induced R _ f inj
  letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
  obtain ⟨inv,sq,degree⟩ := homology_metric f inj adj
  let T := homologyTrace f
  obtain ⟨v,hv⟩ := rational_isometric_embedding (realRosati T) (realRosati_symm T inv)
    (fun x => (sq x).symm)
  let u : ↥(groundOrder A) ≃ₗ[ℤ] L.toAddSubgroup := e.toAddEquiv.toIntLinearEquiv
  let : Module.Finite ℤ L.toAddSubgroup := Module.Finite.of_surjective u.toLinearMap u.surjective
  let : Module.Free ℤ L.toAddSubgroup := Module.Free.of_equiv u
  have unit : ‖(1:R)‖ = Real.sqrt (2*A.dim) := by
    have h := sq 1
    rw [star_one,one_mul,degree] at h
    rw [← h,Real.sqrt_sq (norm_nonneg _)]
  have nz : (1:R) ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at unit
    exact (by positivity : 0 < Real.sqrt (2*(A.dim : ℝ))).ne unit
  have : Nontrivial L.toAddSubgroup := ⟨⟨⟨1,L.one_mem⟩,0,fun h => nz (congrArg Subtype.val h)⟩⟩
  have cap : finrank ℤ L.toAddSubgroup ≤ 4*A.dim^2 := by
    rw [← u.finrank_eq,show 4*A.dim^2 = (2*A.dim)^2 by ring]
    exact bound
  obtain ⟨integer,pos,cs,_⟩ := rosati_data L hs T inv sq tr restriction
  obtain ⟨b,short,_,ind⟩ := sharp_metric_frame L hs hm hcard Module.finrank_pos cap unit integer
    (fourEmbedding v) (four_norm v hv)
    (discrete_of_integer_energy _ integer _ (four_norm v hv)) point polar
  let g := v.comp L.subtype.toAddMonoidHom
  have gnorm (x : L) : ‖g x‖ = ‖(x : R)‖ := hv x.val
  have innerp (x y : L) : (rosatiForm L hs tr x y : ℝ) = inner ℝ (g x) (g y) := by
    have diag (z : L) : ‖g z‖ ^ 2 = (rosatiForm L hs tr z z : ℝ) :=
      (congrArg (fun t : ℝ => t ^ 2) (gnorm z)).trans ((sq z.val).trans
        (restriction (rosatiAdj L hs z * z)))
    have symm : (rosatiForm L hs tr y x : ℝ) = (rosatiForm L hs tr x y : ℝ) := by
      change (tr (rosatiAdj L hs y * x) : ℝ) = (tr (rosatiAdj L hs x * y) : ℝ)
      rw [← restriction, ← restriction]
      change T (star y.val * x.val) = T (star x.val * y.val)
      rw [← inv (star y.val * x.val), star_mul, star_star]
    have h := diag (x+y)
    rw [map_add, norm_add_sq_real, diag, diag] at h
    simp only [map_add, AddMonoidHom.add_apply, Int.cast_add] at h
    linarith
  apply (untwist_homology_det L hs tr basis).trans
  refine disc_le_of_short_vectors (r := ((primeCutoff (count A.dim d) : ℝ)^2)^(4*A.dim^2-1) * Real.sqrt (2*A.dim)) hm cap (by positivity) le_rfl ?_
  exact sharp_metric_gram basis b ind g (rosatiForm L hs tr) innerp _ (by positivity)
    (fun j => (gnorm (b j)).trans_le (short j))
end Q473Plus.Effect.RankTables
