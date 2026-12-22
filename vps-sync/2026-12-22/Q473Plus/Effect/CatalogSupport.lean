import Q473Plus.Effect.UniformCorners
import Q473Plus.Lie.FullSupport
import Q473Plus.Effect.TableDegree

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
open Q473.Main Q473.ModelBridge Q473.GroupTheory Q473Plus.Lie.Primes Swap
open Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem catalog_support {g d D : ℕ}
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (comparison : ComplexComparisonAll) (quotients : HasFiniteQuotients)
    (rankCap : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s))
    (coverage : ∀ j : ProductEntry (2*(2*g*g)) (d*((2*g)^2 * ((2*g)^2).factorial)),
      ∃ k ≤ rankCap, ∃ E : CornerTransport.Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ catalog k ∧ (tableTrace (regularCoefficients E)).det ≠ 0)
    (estimate : ∀ k ≤ rankCap, ∀ s, EuclideanVolumeEstimate k s)
    (splitOrder : ∀ j : Member g d, MemberSplitOrder (chosenHomology comparison)
      (fun a => homologyCoordinates (chosenTorus comparison a).rank) j D) :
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
  apply (geometric_full_support comparison quotients hB hc splitOrder i p hp x hx hk h hf).trans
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
