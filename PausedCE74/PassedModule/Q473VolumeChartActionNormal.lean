import Q473VolumeChartGeometricNormal
import Q473VolumeOrbitInputs
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
open Fin.CommRing in
theorem volume_chart_action_normal {J : Type} [Fintype J]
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
    {Sheets : ℕ → Type} [∀ n, Fintype (Sheets n)] [∀ n, Nonempty (Sheets n)]
    {GroupBase Mon : Type} [Group GroupBase] [Group Mon]
    (N : ℕ → Subgroup GroupBase) [∀ n, (N n).Normal] [∀ n, Fintype (GroupBase ⧸ N n)]
    (anti : Antitone N) (mon : GroupBase →* Mon)
    (kernel : ∀ g : GroupBase, (∀ n, g ∈ N n) → mon g = 1)
    (γ : J → GroupBase) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (Sheets n))
    (pages : ∀ n, (GroupBase ⧸ N n) ≃ Sheets n)
    [∀ n, MulAction GroupBase (Sheets n)]
    (origin : ∀ n, Sheets n) (represent : ∀ n (g : GroupBase),
      pages n (g : GroupBase ⧸ N n) = g • origin n)
    (action : ∀ n i s, σ n i s = γ i • s)
    (d ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop)
    (degree : ∀ n, d n = Fintype.card (Sheets n))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)] [∀ n i, DecidableEq (C n i)] (labels : ∀ n i, Finset (C n i))
    (tag : ∀ n i, I n → Option (C n i))
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (labelEq : ∀ n i, labels n i = discMarked (mon (γ i)) (eps i) (e n i))
    {P : ∀ n i, C n i → Type} [∀ n i c, Fintype (P n i c)]
    (center : ∀ n i, Sheets n → Σ c, P n i c)
    (disc : ∀ n i c (p : P n i c), Fin (e n i c) ≃ {s // center n i s = ⟨c,p⟩})
    (count : ∀ n i c, Fintype.card (P n i c) = deg n i c)
    (start : ∀ n i c, P n i c → Sheets n)
    (orbit : ∀ n i c p (j : Fin (e n i c)),
      (disc n i c p j).val = (σ n i ^ j.val) (start n i c p))
    (period : ∀ n i c p, (σ n i ^ e n i c) (start n i c p) = start n i c p)
    (outside : ∀ n i j, (¬∃ y : ↥(labels n i), tag n i j = some y.val) → IsUnit (x n i j))
    (err : ∀ n i, ↥(labels n i) → ℕ → Polynomial ℝ)
    (low : ∀ n i (y : ↥(labels n i)), ∀ j < e n i y.val,
      (err n i y j).degree < (r : WithBot ℕ))
    (positive : ∀ n i (y : ↥(labels n i)), 0 < e n i y.val)
    (parameter : ∀ n i (y : ↥(labels n i)),
      ∀ j : {j // tag n i j = some y.val}, Γ(Z n, U n j.val))
    (equation : ∀ n i (y : ↥(labels n i)) (j : {j // tag n i j = some y.val}),
      x n i j.val ∣ parameter n i y j ^ e n i y.val)
    (H : J → ℕ → Type) [∀ i k, AddCommGroup (H i k)] [∀ i k, Module ℂ (H i k)]
    [∀ i k, FiniteDimensional ℂ (H i k)]
    (base : ∀ i, ∀ᶠ k in atTop, (finrank ℂ (H i k) : ℝ) = (q i).eval (m k : ℝ))
    (T : ∀ n i, ↥(labels n i) → ℕ → ℕ → Type)
    [∀ n i y j k, AddCommGroup (T n i y j k)] [∀ n i y j k, Module ℂ (T n i y j k)]
    [∀ n i y j k, FiniteDimensional ℂ (T n i y j k)]
    (principal : ∀ n i (y : ↥(labels n i)) j k,
      let coords := volumeMatchedCoordinate (B n k i).sections (tag n i) y.val
      let t := fun a : {a // tag n i a = some y.val} => volumeBranchParameter (x n i) (tag n i) y.val (parameter n i y) a.val
      LinearMap.ker (volumeImageTransition (volumePowerChartMap coords t j)
        (volumePowerChartMap coords t (j+1)) (volumePowerImageKer coords t j))
        →ₗ[ℂ] (Fin (deg n i y.val) → H i k))
    (support : ∀ n i y j k, LinearMap.ker (principal n i y j k) →ₗ[ℂ] T n i y j k)
    (L V : ∀ n i, ↥(labels n i) → ℕ → ℕ → Type)
    [∀ n i y j k, AddCommGroup (L n i y j k)] [∀ n i y j k, Module ℂ (L n i y j k)]
    [∀ n i y j k, AddCommGroup (V n i y j k)] [∀ n i y j k, Module ℂ (V n i y j k)]
    (bound : ∀ n i (y : ↥(labels n i)), ∀ j < e n i y.val, ∀ᶠ k in atTop,
      volumeTwistLift (L n i y j k) (V n i y j k) (principal n i y j k) (support n i y j k) ∧
      (finrank ℂ (T n i y j k) : ℝ) ≤ (err n i y j).eval (m k : ℝ))
    {c : ℝ} (hc : 0 < c)
    {G : ℕ → Type} [∀ k, AddCommGroup (G k)] [∀ k, Module ℂ (G k)]
    {R : ℕ → ℕ → Type} [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ k, FiniteDimensional ℂ (G k)] [∀ n k, FiniteDimensional ℂ (R n k)]
    {K : Type} [Field K] [Algebra ℂ K] [∀ n, Module K (Z n).functionField] [∀ n, IsScalarTower ℂ K (Z n).functionField]
    (coeff : ∀ k, G k →ₗ[ℂ] K) (hcoeff : ∀ k, Function.Injective (coeff k))

    (basis : ∀ n, Fin (d n) → (Z n).functionField)
    (indep : ∀ n, LinearIndependent K (basis n))
    (cut : ∀ n k, G k →ₗ[ℂ] R n k)
    (products : ∀ n, ∀ᶠ k in atTop, ∀ i (a : LinearMap.ker (cut n k)),
      ∃ v, generic n k v = coeff k a.val • basis n i)
    (cutPoly : ℕ → Polynomial ℝ) (cutDegree : ∀ n, (cutPoly n).natDegree ≤ r)
    (cutHilbert : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (R n k) : ℝ) =
      (cutPoly n).eval (m k : ℝ))
    (main : Tendsto (fun k => ((r+1).factorial : ℝ) / (m (ψ k) : ℝ)^(r+1) *
      finrank ℂ (G (ψ k))) atTop (𝓝 (2 * c)))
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
      (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ENNReal.ofReal (c / 2) ≤
        liminf (fun n : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
          (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
            finrank ℂ (Y (φ n) j).regular / d (φ n))) atTop) atTop) ∧
      ∀ b : ENNReal, b < ENNReal.ofReal (c / 2) → ∀ᶠ n in atTop,
        ∀ N : ℕ, ∃ j ≥ N, 0 < j ∧ b < ENNReal.ofReal
          (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular / d n) := by
  classical
  have turn : ∀ n i c p j, σ n i (disc n i c p j).val = (disc n i c p (j+1)).val :=
    fun n i c p => volume_disc_orbit_turn (σ n i) (e n i c) (start n i c p)
      (fun j => (disc n i c p j).val) (orbit n i c p) (period n i c p)
  have small := fun n => volume_cut_hilbert_zero hm r (cutPoly n) (cutDegree n)
    (fun k => finrank ℂ (R n k)) (cutHilbert n)
  have equivariant : ∀ n i a, pages n (γ i • a) = σ n i (pages n a) := by
    intro n i a
    rw [action]
    exact volume_pages_action (N n) (pages n) (origin n) (represent n) (γ i) a
  exact volume_chart_geometric_normal hm Z U hZ w x chart generic matching hx B r q bd
    intersection lead (Sheets := Sheets) N anti mon kernel γ eps pos σ pages equivariant
    d ψ hψ degree labels tag e deg labelEq center disc count turn outside err low
    positive parameter equation H base T principal support L V bound hc (G := G) (R := R)
    (K := K) coeff hcoeff basis indep cut products small main Y faithful pull incl read unit compat hz orders
#print axioms volume_chart_action_normal
end Q473Plus.Cad
