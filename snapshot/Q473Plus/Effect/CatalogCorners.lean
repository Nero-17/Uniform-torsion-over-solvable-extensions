import Q473Plus.Lie.IntrinsicSupport
namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
open Q473.Main Q473.ModelBridge Q473.GroupTheory Q473Plus.Lie.Primes Swap
open Q473.DepthBridge Q473.PrimeBridge Q473.Variety

open scoped TensorProduct
open Q473.PolarBridge AlgebraicGeometry

theorem catalog_bounded_corners {m d : ℕ}
    (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*m) d, ∃ k ≤ rankCap,
      ∃ E : Coordinates (1 : productOrder j) k, regularCoefficients E ∈ catalog k)
    (estimate : ∀ k ≤ rankCap, ∀ s, EuclideanVolumeEstimate k s)
    (j : ProductEntry (2*m) d) :
    ∃ B : ℕ, 0 < B ∧ BoundedCorners (productOrder j) B ∧
      ∀ t ≤ m, B^(2*t) ≤ candidateBound rankCap m catalog := by
  let b := (Finset.range (rankCap+1)).sup fun s => (catalog s).sup tableBound
  let c := (Finset.range (rankCap+1)).sup fun s =>
    (catalog s).sup fun a => (tableTrace a).det.natAbs
  obtain ⟨k,hk,E,mem⟩ := coverage j
  let F : IntermediateField j.K (AlgebraicClosure j.K) := ⊥
  let : NumberField F := NumberField.of_module_finite j.K F
  obtain ⟨B⟩ := exists_pullback_model j.variety (baseSpecMap F)
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    (naturalFieldRingEquiv F B).toIntAlgEquiv
  have : IsSemisimpleRing (ℚ ⊗[ℤ] productOrder j) :=
    e.toRingEquiv.isSemisimpleRing_iff.mp (ss B.variety)
  obtain ⟨_, _, _, _, _, _, _, free, finite⟩ :=
    fixedRational (IntegralComparison.actions comparison.integral) j.variety F
  have nondeg := semisimple_table_nondegenerate E
  let Δ := (tableTrace (regularCoefficients E)).det.natAbs
  letI : NeZero Δ := ⟨Int.natAbs_ne_zero.mpr nondeg⟩
  have hm : tableBound (regularCoefficients E) ≤ b := by
    apply Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact Finset.le_sup (f := tableBound) mem
  have hd : Δ ≤ c := by
    apply Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact Finset.le_sup (f := fun a => (tableTrace a).det.natAbs) mem
  have h := computed_bounded_corners E Δ (by rw [← tableTrace_eq]) hk hm hd (estimate k hk)
  have hc : 0 < c := lt_of_lt_of_le (NeZero.pos Δ) hd
  obtain ⟨pos,pow⟩ := multiplier_power rankCap b c m hc
  refine ⟨_,pos,h,fun t ht => ?_⟩
  exact (Nat.pow_le_pow_right pos (Nat.mul_le_mul_left 2 ht)).trans pow

end Q473Plus.Effect.RankTables
