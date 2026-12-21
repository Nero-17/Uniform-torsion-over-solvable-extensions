import Q473VolumeEnvelopeTwist
import Q473VolumeEnvelopeEquation
import Q473VolumeSharpChartTwistedLimit
import Q473VolumeSharpChartAtlasRays
import Q473VolumeEnvelopePower
import Q473VolumeSharpChartPowerOrderLimit
import Q473VolumeBranchParameter
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 7000000
theorem volume_envelope_rays {J : Type} [Fintype J]
    (Q : ℕ) (hQ : 0 < Q)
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
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (Q*k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    (r : ℕ) (q : J → Polynomial ℝ) (bd : ∀ i, (q i).natDegree ≤ r)
    (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (q i).coeff r = intersection i)
    {S : ℕ → J → Type} [∀ n i, Fintype (S n i)]
    (marked : ∀ n i, S n i → Prop) [∀ n i, DecidablePred (marked n i)]
    (d : ℕ → ℕ)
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
    (positive : ∀ n i (y : ↥(labels n i)), 0 < e n i y.val)
    (parameter : ∀ n i (y : ↥(labels n i)),
      ∀ j : {j // tag n i j = some y.val}, Γ(Z n, U n j.val))
    (equation : ∀ n i (y : ↥(labels n i)) (j : {j // tag n i j = some y.val}),
      x n i j.val ∣ parameter n i y j ^ e n i y.val)
    (H : J → ℕ → Type) [∀ i k, AddCommGroup (H i k)] [∀ i k, Module ℂ (H i k)]
    [∀ i k, FiniteDimensional ℂ (H i k)]
    (base : ∀ i, ∀ᶠ k in atTop, (finrank ℂ (H i k) : ℝ) = (q i).eval ((Q*k : ℕ) : ℝ))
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
      (finrank ℂ (T n i y j k) : ℝ) ≤ (err n i y j).eval ((Q*k : ℕ) : ℝ))
    {c : ℝ} (hc : 0 < c)
    {G : ℕ → Type} [∀ k, AddCommGroup (G k)] [∀ k, Module ℂ (G k)]
    {R : ℕ → ℕ → Type} [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ k, FiniteDimensional ℂ (G k)] [∀ n k, FiniteDimensional ℂ (R n k)]
    {K : Type} [Field K] [Algebra ℂ K] [∀ n, Module K (Z n).functionField] [∀ n, IsScalarTower ℂ K (Z n).functionField]
    (coeff : ∀ k, G (Q*k) →ₗ[ℂ] K) (hcoeff : ∀ k, Function.Injective (coeff k))

    (basis : ∀ n, Fin (d n) → (Z n).functionField)
    (indep : ∀ n, LinearIndependent K (basis n))
    (cut : ∀ n k, G (Q*k) →ₗ[ℂ] R n k)
    (products : ∀ n, ∀ᶠ k in atTop, ∀ i (a : LinearMap.ker (cut n k)),
      ∃ v, generic n k v = coeff k a.val • basis n i)
    (cutPoly : ℕ → Polynomial ℝ) (cutDegree : ∀ n, (cutPoly n).natDegree ≤ r)
    (cutUpper : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (R n k) : ℝ) ≤
      (cutPoly n).eval ((Q*k : ℕ) : ℝ))
    (upperSpace : ℕ → Type) [∀ k, AddCommGroup (upperSpace k)]
    [∀ k, Module ℂ (upperSpace k)] [∀ k, FiniteDimensional ℂ (upperSpace k)]
    (embed : ∀ᶠ k in atTop, ∃ f : G (Q*k) →ₗ[ℂ] upperSpace k, Function.Injective f)
    (poly : Polynomial ℝ) (polyDegree : poly.natDegree ≤ r + 1)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (upperSpace k) : ℝ) = poly.eval ((Q*k : ℕ) : ℝ))
    (big : ∀ N : ℕ, ∃ k ≥ N, c ≤ ((r+1).factorial : ℝ) / ((Q*k : ℕ) : ℝ)^(r+1) *
      finrank ℂ (G (Q*k)))
    {D : Type} (Y : ℕ → ∀ j, Resolution D j)
    [∀ n k, FiniteDimensional ℂ (Y n (Q*k)).regular]
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    (faithful : ∀ n k, Function.Injective (generic n k))
    [∀ n k j, IsNoetherianRing ((Y n (Q*k)).S j)]
    [∀ n k j, IsIntegrallyClosed ((Y n (Q*k)).S j)]
    (pull : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (Q*k) (x n))
      →ₗ[ℂ] (Y n (Q*k)).M)
    (incl : ∀ n, (Z n).functionField →+* W n)
    (read : ∀ n k, (Y n (Q*k)).M → W n)
    (unit : ∀ n, ℕ → (W n)ˣ)
    (compat : ∀ n k t, read n k (pull n k t) = (unit n k : W n) * incl n t.val)
    (hz : ∀ n k j, ((Y n (Q*k)).C j).z ((Y n (Q*k)).C j).a ≠ 0)
    (rays : ∀ n k j (P : Ideal ((Y n (Q*k)).S j)) [P.IsPrime], P.height ≤ 1 →
      Vol473RayChart (Z n) (U n) (hZ n) (w n k) (Q*k) (x n) (algebraMap ((Y n (Q*k)).S j) (Localization.AtPrime P)
        (((Y n (Q*k)).C j).z ((Y n (Q*k)).C j).a))
        (fun t => algebraMap ((Y n (Q*k)).S j) (Localization.AtPrime P)
          ((Y n (Q*k)).logChart j (pull n k t))))
    (ample : ℕ → ℕ → Type) [∀ n j, AddCommGroup (ample n j)]
    [∀ n j, Module ℂ (ample n j)] [∀ n j, FiniteDimensional ℂ (ample n j)]
    (modelEmbed : ∀ n, ∀ᶠ j in atTop, ∃ f : (Y n j).regular →ₗ[ℂ] ample n j,
      Function.Injective f)
    (modelPoly : ℕ → Polynomial ℝ) (modelDegree : ∀ n, (modelPoly n).natDegree ≤ r+1)
    (modelHilbert : ∀ n, ∀ᶠ j in atTop,
      (finrank ℂ (ample n j) : ℝ) = (modelPoly n).eval (j : ℝ)) :
    0 < volumeMultiplePeak r Q (fun j => finrank ℂ (G j)) ∧
    ∀ n, (d n : ℝ) * volumeMultiplePeak r Q (fun j => finrank ℂ (G j)) - ((r+1 : ℕ) : ℝ) *
      (∑ i, intersection i * ((Finset.univ.filter (marked n i)).card : ℝ)) ≤
        sInf {x : ℝ | ∀ᶠ j : ℕ in atTop, ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) *
        finrank ℂ (Y n j).regular ≤ x} := by
  classical
  refine volume_envelope_twist Q hQ Z U hZ w x chart generic matching hx B r q bd
    intersection lead marked d labels tag e deg center disc count same outside err low
    positive parameter equation H base T principal support L V bound hc (G := G) (R := R) (K := K) coeff hcoeff basis indep cut products
    cutPoly cutDegree cutUpper upperSpace embed poly polyDegree hilbert big
    Y faithful pull incl read unit compat hz ?_ ample modelEmbed modelPoly modelDegree modelHilbert
  intro n k j P hp hP
  rcases rays n k j P hP with hu | ⟨i, φ, E, l, D, ε, s, fin, mark, N, a, V, c,
    hε, he, hs, ray, clear, short, branch, rule, localChart⟩
  · exact .inl hu
  · exact vol473OrderOfMarkedSections (Z n) (U n) (hZ n) (w n k) (Q*k) (x n) i
      φ _ _ E l D ε s fin mark hε he hs a V c ray clear short branch rule localChart
#print axioms volume_envelope_rays
end Q473Plus.Cad
