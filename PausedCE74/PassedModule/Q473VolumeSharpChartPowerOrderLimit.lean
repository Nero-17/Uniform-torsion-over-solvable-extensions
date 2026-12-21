import Q473VolumeSharpChartOrderLiminf
import Q473VolumeMatchingPowerUpper
import Vol473OrderJoin
import Q473VolumeRestrict
import Q473VolumeSharpTaggedAtlasRetained
import Q473VolumeCycleCenterDisc
import Q473Plus.Volume.AtlasCost
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 7000000
theorem volume_sharp_chart_power_order_limit {J : Type} [Fintype J]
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
    (outside : ∀ n i j, (¬∃ y : ↥(labels n i), tag n i j = some y.val) → IsUnit (x n i j))
    (err : ∀ n i, ↥(labels n i) → ℕ → Polynomial ℝ)
    (low : ∀ n i (y : ↥(labels n i)), ∀ j < e n i y.val,
      (err n i y j).degree < (r : WithBot ℕ))
    (u : ∀ n i, ↥(labels n i) → ∀ j, Fibre (x n i) j)
    (nil : ∀ n i (y : ↥(labels n i)) j, u n i y j ^ e n i y.val = 0)
    (H : J → ℕ → Type) [∀ i k, AddCommGroup (H i k)] [∀ i k, Module ℂ (H i k)]
    [∀ i k, FiniteDimensional ℂ (H i k)]
    (base : ∀ i, ∀ᶠ k in atTop, (finrank ℂ (H i k) : ℝ) = (q i).eval (m k : ℝ))
    (T : ∀ n i, ↥(labels n i) → ℕ → ℕ → Type)
    [∀ n i y j k, AddCommGroup (T n i y j k)] [∀ n i y j k, Module ℂ (T n i y j k)]
    [∀ n i y j k, FiniteDimensional ℂ (T n i y j k)]
    (principal : ∀ n i (y : ↥(labels n i)) j k,
      let coords := volumeMatchedCoordinate (B n k i).sections (tag n i) y.val
      let t := fun a : {a // tag n i a = some y.val} => u n i y a.val
      LinearMap.ker (volumeImageTransition (volumePowerChartMap coords t j)
        (volumePowerChartMap coords t (j+1)) (volumePowerImageKer coords t j))
        →ₗ[ℂ] (Fin (deg n i y.val) → H i k))
    (support : ∀ n i y j k, LinearMap.ker (principal n i y j k) →ₗ[ℂ] T n i y j k)
    (bound : ∀ n i (y : ↥(labels n i)), ∀ j < e n i y.val, ∀ᶠ k in atTop,
      Function.Injective (support n i y j k) ∧
      (finrank ℂ (T n i y j k) : ℝ) ≤ (err n i y j).eval (m k : ℝ))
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
      ENNReal.ofReal c ≤ liminf (fun n : ℕ =>
        limsup (fun j : ℕ => ENNReal.ofReal
          (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
            finrank ℂ (Y n j).regular / d n)) atTop) atTop := by
  classical
  refine volume_sharp_chart_order_liminf hm Z U hZ w x chart generic matching hx B r q bd
    intersection lead marked d ψ hψ hd mass labels tag e deg center disc count same ?_ err
    ?_ hc peak Y faithful pull incl read unit compat hz orders
  · intro n i k a j hj
    by_contra h
    exact hj (volumeAtlasMarkedSupport (B n k i) (tag n i) (labels n i) (outside n i) a j h)
  · intro n i y
    exact volumeMatchedPowerUpper r (deg n i y.val) (e n i y.val) (q i) m
      (fun k => (B n k i).sections) (tag n i) y.val (u n i y) (nil n i y)
      (H i) (T n i y) (base i) (principal n i y) (support n i y) (err n i y)
      (low n i y) (bound n i y)
#print axioms volume_sharp_chart_power_order_limit
end Q473Plus.Cad
