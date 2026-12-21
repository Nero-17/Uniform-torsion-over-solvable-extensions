import Q473VolumeChartOrderLiminf
import Q473VolumeNonsurjectiveBranchUpper
import Vol473OrderJoin
import Q473VolumeRestrict
import Q473VolumeTaggedAtlasRetained
import Q473VolumeCycleCenterDisc
import Q473Plus.Volume.AtlasCost
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 4800000
theorem volume_chart_kernel_order_limit {J : Type} [Fintype J]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    {I : ℕ → Type} [∀ n, Finite (I n)]
    (U : ∀ n, I n → (Z n).Opens) [∀ n j, Nonempty (U n j)]
    [∀ n j, Algebra ℂ Γ(Z n, U n j)]
    (hZ : ∀ n j (z : ℂ), (Z n).germToFunctionField (U n j)
      (algebraMap ℂ Γ(Z n, U n j) z) = algebraMap ℂ (Z n).functionField z)
    (w : ∀ n, ℕ → I n → (Z n).functionFieldˣ)
    (x : ∀ n, J → ∀ j, Γ(Z n, U n j))
    {A : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    (chart : ∀ n k j, A n k →ₗ[ℂ] Γ(Z n, U n j))
    (generic : ∀ n k, A n k →ₗ[ℂ] (Z n).functionField)
    (matching : ∀ n k t j, genericSection (Z n) (U n) (w n k) j (hZ n j)
      (chart n k j t) = generic n k t)
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    (r : ℕ) (q : J → Polynomial ℝ) (bd : ∀ i, (q i).natDegree ≤ r)
    (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (d ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop)
    (hd : ∀ n, 0 < d n)
    (mass : ∀ i, Tendsto (fun n =>
      ((Finset.univ.filter (marked n i)).card : ℝ) / d n) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)] [∀ n i, DecidableEq (C n i)] (labels : ∀ n i, Finset (C n i))
    (tag : ∀ n i, I n → Option (C n i))
    (e deg : ∀ n i, C n i → ℕ)
    {P : ∀ n i, C n i → Type} [∀ n i c, Fintype (P n i c)]
    (center : ∀ n i, S n i → Σ c, P n i c)
    (disc : ∀ n i c (p : P n i c), Fin (e n i c) ≃ {s // center n i s = ⟨c,p⟩})
    (count : ∀ n i c, Fintype.card (P n i c) = deg n i c)
    (same : ∀ n i s, marked n i s ↔ (center n i s).1 ∈ labels n i)
    (outside : ∀ n i k (a : (B n k i).sections) j,
      (¬∃ y : ↥(labels n i), tag n i j = some y.val) → a.val j = 0)
    (err : ∀ n i, ↥(labels n i) → ℕ → Polynomial ℝ)
    (V : ∀ n i, ↥(labels n i) → ℕ → ℕ → Type)
    [∀ n i y k j, AddCommGroup (V n i y k j)] [∀ n i y k j, Module ℂ (V n i y k j)]
    [∀ n i y k j, FiniteDimensional ℂ (V n i y k j)]
    (zero : ∀ n i y, ∀ᶠ k in atTop, finrank ℂ (V n i y k 0) = 0)
    (endpoint : ∀ n i (y : ↥(labels n i)), ∀ᶠ k in atTop,
      Nonempty (↥(LinearMap.range (volumeBranchRestriction (B n k i).sections (tag n i) y.val))
        ≃ₗ[ℂ] V n i y k (e n i y.val)))
    (low : ∀ n i (y : ↥(labels n i)), ∀ j < e n i y.val, (err n i y j).degree < (r : WithBot ℕ))
    (layer : ∀ n i (y : ↥(labels n i)), ∀ j < e n i y.val, ∀ᶠ k in atTop,
      ∃ π : V n i y k (j+1) →ₗ[ℂ] V n i y k j, (finrank ℂ (LinearMap.ker π) : ℝ) ≤
        (deg n i y.val : ℝ) * (q i).eval (m k : ℝ) + (err n i y j).eval (m k : ℝ))
    {c : ℝ} (hc : 0 < c)
    (peak : ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      2 * c - ε < ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
        finrank ℂ (A n (ψ k)) / d n)
    {D : Type} (Y : ℕ → ∀ j, Resolution D j)
    [∀ n k, FiniteDimensional ℂ (Y n (m k)).regular]
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    (faithful : ∀ n k, Function.Injective (generic n k))
    [∀ n k j, IsNoetherianRing ((Y n (m k)).S j)]
    [∀ n k j, IsIntegrallyClosed ((Y n (m k)).S j)]
    (pull : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))
      →ₗ[ℂ] (Y n (m k)).M)
    (incl : ∀ n, (Z n).functionField →+* W n)
    (read : ∀ n k, (Y n (m k)).M → W n)
    (unit : ∀ n, ℕ → (W n)ˣ)
    (compat : ∀ n k t, read n k (pull n k t) = (unit n k : W n) * incl n t.val)
    (hz : ∀ n k j, ((Y n (m k)).C j).z ((Y n (m k)).C j).a ≠ 0)
    (orders : ∀ n k j (P : Ideal ((Y n (m k)).S j)) [P.IsPrime], P.height ≤ 1 →
      vol473LocalOrder (algebraMap ((Y n (m k)).S j) (Localization.AtPrime P)
        (((Y n (m k)).C j).z ((Y n (m k)).C j).a))
        (fun t => algebraMap ((Y n (m k)).S j) (Localization.AtPrime P)
          ((Y n (m k)).logChart j (pull n k t))) (m k)) :
      ENNReal.ofReal (c / 2) ≤ liminf (fun n : ℕ =>
        limsup (fun j : ℕ => ENNReal.ofReal
          (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
            finrank ℂ (Y n j).regular / d n)) atTop) atTop := by
  classical
  refine volume_chart_order_liminf hm Z U hZ w x chart generic matching hx B r q bd
    intersection lead marked d ψ hψ hd mass labels tag e deg center disc count same outside err
    ?_ hc peak Y faithful pull incl read unit compat hz orders
  intro n i y
  obtain ⟨hdg, hu⟩ := volume_nonsurjective_branch_upper (e n i y.val) (deg n i y.val)
    r (q i) m (err n i y) (V n i y) (zero n i y) (low n i y) (layer n i y)
  refine ⟨hdg, ?_⟩
  filter_upwards [hu, endpoint n i y] with k hk he
  obtain ⟨eq⟩ := he
  rw [eq.finrank_eq]
  exact hk
#print axioms volume_chart_kernel_order_limit
end Q473Plus.Cad
