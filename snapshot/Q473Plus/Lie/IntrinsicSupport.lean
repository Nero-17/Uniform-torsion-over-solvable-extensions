import Q473Plus.Lie.DirectReduction
import Q473Plus.Effect.GroundSupport
import Q473.Main.ArithmeticUniformity

namespace Q473Plus.Effect.Swap
open Q473.Main Q473.ModelBridge Q473.Rank Q473.Limit Q473.Variety
open Q473.DepthBridge Q473.PrimeBridge Q473.GroupTheory Q473Plus.Lie.Primes

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (i : Member g d)

theorem intrinsic_full_support {B D : ℕ}
    (comparison : ComplexComparisonAll) (quotients : HasFiniteQuotients)
    (hB : 0 < B)
    (hcorner : ∀ j : ProductEntry (2*(2*g*g)) (d*solvableLineBound (2*g)),
      BoundedCorners (productOrder j) B)
    (geo : AnalyticDecomposition comparison g d)
    (discriminant : ∀ j : Member g d,
      let A := basisMatrices (chosenHomology comparison)
        (fun a => homologyCoordinates (chosenTorus comparison a).rank) j
      let M := Matrix.of fun s t => (A s * A t).trace
      M.det ≠ 0 ∧ M.det.natAbs ≤ D) :
    Supported g d (max (B^(2*(2*g*g))) (max D (2*g+1))) := by
  let r := chosenHomology comparison (g := g) (d := d)
  let T := chosenTorus comparison (g := g) (d := d)
  let c := fun j => homologyCoordinates (T j).rank
  let E := torusFamily r T
  intro i p hp x hx hk h hf
  letI : Fact p.Prime := ⟨hp⟩
  let τ := familyRepresentation (fun j => (⊤ : Subgroup (Gal j.K))) E i p (c i)
  have hs := geometric_full_member_stable comparison quotients hB hcorner i p
  obtain ⟨v,hv,hσ⟩ := levelOne_fixed_vector τ
    ((E i p (c i)).coord 1 Nat.zero_lt_one).toAddMonoidHom
    ((E i p (c i)).coord 1 Nat.zero_lt_one).injective
    (familyRepresentation_apply (fun j => (⊤ : Subgroup (Gal j.K))) E i p (c i) 1 Nat.zero_lt_one) x hx hk
  letI : Finite (ModImage τ) := modImage_finite τ
  let M := Matrix.of fun s t => (basisMatrices r c i s * basisMatrices r c i t).trace
  obtain ⟨hM,hd⟩ := discriminant i
  refine prime_bound_of_trace_model (D := D) _ (modAction τ) hs v hv h ?_
    (fun hD _ L => direct_member_model r c i (L := L) M (fun _ _ => rfl) hM hd hD (geo i))
  intro u hu
  rw [← Subgroup.map_derivedSeries_eq (modProjection_surjective τ) h] at hu
  obtain ⟨σ, hσ', rfl⟩ := hu
  have hm : modAction τ (modProjection τ σ) = (τ σ).val.map PadicInt.toZMod :=
    Matrix.ext fun a b => modAction_apply τ σ a b
  rw [hm]
  exact hσ σ (hf σ.val (Subgroup.map_derivedSeries_le_derivedSeries
    (⊤ : Subgroup (Gal i.K)).subtype h ⟨σ, hσ', rfl⟩))

end Q473Plus.Effect.Swap

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
open Q473.Main Q473.ModelBridge Q473.GroupTheory Q473Plus.Lie.Primes Swap
open Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem intrinsic_catalog_support {g d D : ℕ}
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (comparison : ComplexComparisonAll) (quotients : HasFiniteQuotients)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*(2*g*g)) (d*((2*g)^2 * ((2*g)^2).factorial)),
      ∃ k ≤ rankCap, ∃ E : CornerTransport.Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ catalog k ∧ (tableTrace (regularCoefficients E)).det ≠ 0)
    (estimate : ∀ k ≤ rankCap, ∀ s, EuclideanVolumeEstimate k s)
    (geo : AnalyticDecomposition comparison g d)
    (discriminant : ∀ j : Member g d,
      let A := basisMatrices (chosenHomology comparison)
        (fun a => homologyCoordinates (chosenTorus comparison a).rank) j
      let M := Matrix.of fun s t => (A s * A t).trace
      M.det ≠ 0 ∧ M.det.natAbs ≤ D) :
    Supported g d (max (candidateBound rankCap (2*g^2) catalog) (max D (2*g+1))) := by
  let b := (Finset.range (rankCap+1)).sup fun s => (catalog s).sup tableBound
  let c := (Finset.range (rankCap+1)).sup fun s =>
    (catalog s).sup fun a => (tableTrace a).det.natAbs
  let B := max 1 (uniformMultiplier rankCap b c)
  have hB : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hc : ∀ j : ProductEntry (2*(2*g*g)) (d*solvableLineBound (2*g)),
      BoundedCorners (productOrder j) B := by
    rw [solvableLineBound_eq]
    intro j
    obtain ⟨k,hk,E,mem,nondeg⟩ := coverage j
    let Δ := (tableTrace (regularCoefficients E)).det.natAbs
    letI : NeZero Δ := ⟨Int.natAbs_ne_zero.mpr nondeg⟩
    have hm : tableBound (regularCoefficients E) ≤ b := by
      apply Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      exact Finset.le_sup (f := tableBound) mem
    have hd : Δ ≤ c := by
      apply Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      exact Finset.le_sup (f := fun a => (tableTrace a).det.natAbs) mem
    have h := computed_bounded_corners E Δ (by rw [← tableTrace_eq]) hk hm hd (estimate k hk)
    intro e he
    obtain ⟨m,hm',hw⟩ := h e he
    exact ⟨m,hm'.trans (le_max_right _ _),hw⟩
  intro i p hp x hx hk h hf
  apply (intrinsic_full_support comparison quotients hB hc geo discriminant i p hp x hx hk h hf).trans
  apply max_le _ (le_max_right _ _)
  by_cases h1 : uniformMultiplier rankCap b c ≤ 1
  · rw [show B = 1 from max_eq_left h1,one_pow]
    omega
  rw [show B = uniformMultiplier rankCap b c from max_eq_right (by omega)]
  have hpos : 0 < c := by
    by_contra! hn
    have hz : c = 0 := by omega
    simp [hz,uniformMultiplier] at h1
  rw [show 2*g*g = 2*g^2 by ring]
  exact (multiplier_power rankCap b c (2*g^2) hpos).2.trans (le_max_left _ _)

end Q473Plus.Effect.RankTables

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
open Q473.Main Q473.ModelBridge Q473.GroupTheory Q473Plus.Lie.Primes Swap
open Q473.DepthBridge Q473.PrimeBridge Q473.Variety

open scoped TensorProduct
open Q473.PolarBridge AlgebraicGeometry

theorem ground_intrinsic_catalog_support {g d D : ℕ}
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (comparison : ComplexComparisonAll) (quotients : HasFiniteQuotients)
    (ss : GroundSemisimplicity)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*(2*g*g)) (d*((2*g)^2 * ((2*g)^2).factorial)),
      ∃ k ≤ rankCap, ∃ E : CornerTransport.Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ catalog k)
    (estimate : ∀ k ≤ rankCap, ∀ s, EuclideanVolumeEstimate k s)
    (geo : AnalyticDecomposition comparison g d)
    (discriminant : ∀ j : Member g d,
      let A := basisMatrices (chosenHomology comparison)
        (fun a => homologyCoordinates (chosenTorus comparison a).rank) j
      let M := Matrix.of fun s t => (A s * A t).trace
      M.det ≠ 0 ∧ M.det.natAbs ≤ D) :
    Supported g d (max (candidateBound rankCap (2*g^2) catalog) (max D (2*g+1))) := by
  refine intrinsic_catalog_support comparison quotients rankCap catalog ?_ estimate geo discriminant
  intro j
  obtain ⟨k,hk,E,mem⟩ := coverage j
  refine ⟨k,hk,E,mem,?_⟩
  let F : IntermediateField j.K (AlgebraicClosure j.K) := ⊥
  let : NumberField F := NumberField.of_module_finite j.K F
  obtain ⟨B⟩ := exists_pullback_model j.variety (baseSpecMap F)
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    (naturalFieldRingEquiv F B).toIntAlgEquiv
  have : IsSemisimpleRing (ℚ ⊗[ℤ] productOrder j) :=
    e.toRingEquiv.isSemisimpleRing_iff.mp (ss B.variety)
  obtain ⟨_, _, _, _, _, _, _, free, finite⟩ :=
    fixedRational (IntegralComparison.actions comparison.integral) j.variety F
  exact semisimple_table_nondegenerate E

end Q473Plus.Effect.RankTables

