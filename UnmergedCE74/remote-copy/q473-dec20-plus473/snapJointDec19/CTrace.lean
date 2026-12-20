import MetricSharpDisc
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 4000000
namespace Q473Plus.Effect.RankTables
open Matrix
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety CornerTransport
open Q473.Polar Coleman Module
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

    {R Y : Type} [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] [StarRing R] [Finite Y]
theorem sharp_ground_matrix_disc (rankData : Module.Free ℤ ↥(groundOrder A) ∧ Module.Finite ℤ ↥(groundOrder A) ∧ Module.finrank ℤ ↥(groundOrder A) ≤ (2*A.dim)^2) (hm : 0 < A.dim)
    (L : Subring R) (e : ↥(groundOrder A) ≃+* ↥L)
    (hs : ∀ z ∈ L, star z ∈ L)
    (count : ℕ → ℕ → ℕ) {d : ℕ} (hcard : Nat.card Y ≤ count A.dim d)
    (f : R →ₐ[ℚ] Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℝ)
    (inj : Function.Injective f) (adj : ∀ x, f (star x) = (f x)ᴴ)
    {n k : ℕ} (ρ : ↥(groundOrder A) →+* Matrix (Fin n) (Fin n) ℤ)
    (restriction : ∀ x : ↥(groundOrder A), (f (e x).val).trace = ((ρ x).trace : ℝ))
    (basis : Basis (Fin k) ℤ ↥(groundOrder A)) :
    letI := NormedRing.induced R _ f inj
    letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
    ∀ (point : L → PolarPrime (Coleman.primeCutoff (count A.dim d)) → Y),
    ( ∀ z : L, ∀ s t : PolarPrime (Coleman.primeCutoff (count A.dim d)), point z s = point z t →
      ∃ f : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, f x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x)) →
    (Matrix.of fun i j => (ρ (basis i) * ρ (basis j)).trace).det.natAbs ≤
      delta A.dim (count A.dim d) := by
  intro point polar
  letI := NormedRing.induced R _ f inj
  letI : NormedSpace ℚ R := NormedSpace.induced ℚ R _ f
  let tr : L →+ ℤ :=
    { toFun := fun x => (ρ (e.symm x)).trace
      map_zero' := by simp
      map_add' := by intros; simp }
  have agree (x : L) : (f x.val).trace = (tr x : ℝ) := by
    change (f x.val).trace = ((ρ (e.symm x)).trace : ℝ)
    simpa only [RingEquiv.apply_symm_apply] using restriction (e.symm x)
  have bound := sharp_homology_disc rankData hm L e hs count hcard f inj adj tr agree point polar
  have hk : finrank ℤ L.toAddSubgroup = k := by
    let u : ↥(groundOrder A) ≃ₗ[ℤ] L.toAddSubgroup := e.toAddEquiv.toIntLinearEquiv
    simpa using finrank_eq_card_basis (basis.map u)
  rw [hk] at bound
  let c := basis.map e.toAddEquiv.toIntLinearEquiv
  have entry (i j : Fin k) : tr (c i * c j) = (ρ (basis i) * ρ (basis j)).trace := by
    change (ρ (e.symm (e (basis i) * e (basis j)))).trace = _
    rw [map_mul, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, map_mul]
  simpa only [entry] using bound c
end Q473Plus.Effect.RankTables
