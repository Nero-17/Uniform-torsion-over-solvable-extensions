import Q473VolumeIndexSectionTail
import Q473VolumeNormalQuotientPeak
open AlgebraicGeometry Module Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
open Fin.CommRing in
theorem volume_normal_curve_diagonal {J : Type} [Fintype J]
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
    {Γ₀ Mon : Type} [Group Γ₀] [Group Mon]
    (N : ℕ → Subgroup Γ₀) [∀ n, (N n).Normal] [∀ n, Fintype (Γ₀ ⧸ N n)]
    (anti : Antitone N) (mon : Γ₀ →* Mon)
    (kernel : ∀ g : Γ₀, (∀ n, g ∈ N n) → mon g = 1)
    (γ : J → Γ₀) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)] [∀ n i, DecidableEq (C n i)] (labels : ∀ n i, Finset (C n i))
    (tag : ∀ n i, I n → Option (C n i))
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (labelEq : ∀ n i, labels n i = discMarked (mon (γ i)) (eps i) (e n i))
    (atlas : ∀ n i, Vol473DiscAtlas (MulAction.toPermHom Γ₀ (Γ₀ ⧸ N n) (γ i)) (e n i) (deg n i))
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

    (basis : ∀ n, Fin (Fintype.card (Γ₀ ⧸ N n)) → (Z n).functionField)
    (indep : ∀ n, LinearIndependent K (basis n))
    (cut : ∀ n k, G k →ₗ[ℂ] R n k)
    (products : ∀ n, ∀ᶠ k in atTop, ∀ i (a : LinearMap.ker (cut n k)),
      ∃ v, generic n k v = coeff k a.val • basis n i)
    (cutPoly : ℕ → Polynomial ℝ) (cutDegree : ∀ n, (cutPoly n).natDegree ≤ r)
    (cutUpper : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (R n k) : ℝ) ≤
      (cutPoly n).eval (m k : ℝ))
    (upperSpace : ℕ → Type) [∀ k, AddCommGroup (upperSpace k)]
    [∀ k, Module ℂ (upperSpace k)] [∀ k, FiniteDimensional ℂ (upperSpace k)]
    (embed : ∀ᶠ k in atTop, ∃ f : G k →ₗ[ℂ] upperSpace k, Function.Injective f)
    (poly : Polynomial ℝ) (polyDegree : poly.natDegree ≤ r + 1)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (upperSpace k) : ℝ) = poly.eval (m k : ℝ))
    (big : ∀ N : ℕ, ∃ k ≥ N, c ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (G k))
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
    (rays : ∀ n k j (P : Ideal ((Y n (m k)).S j)) [P.IsPrime], P.height ≤ 1 →
      Vol473RayChart (Z n) (U n) (hZ n) (w n k) (m k) (x n) (algebraMap ((Y n (m k)).S j) (Localization.AtPrime P)
        (((Y n (m k)).C j).z ((Y n (m k)).C j).a))
        (fun t => algebraMap ((Y n (m k)).S j) (Localization.AtPrime P)
          ((Y n (m k)).logChart j (pull n k t)))) 
    (curve : r = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      (ENNReal.ofReal b ≤ liminf (fun n : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
        ((finrank ℂ (Y (φ n) j).regular : ℝ) / j / (N (φ n)).index)) atTop) atTop) ∧
      ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop,
        b * ((N (φ n)).index : ℝ) * (j n : ℝ) <
          finrank ℂ (Y (φ n) (j n)).regular := by
  classical
  obtain ⟨a, ha, sub, tail⟩ := volume_normal_quotient_peak hm Z U hZ w x chart generic matching hx B r q bd
    intersection lead N anti mon kernel γ eps pos labels tag e deg labelEq atlas outside
    err low positive parameter equation H base T principal support L V bound hc
    (G := G) (R := R) (K := K) coeff hcoeff basis indep cut products cutPoly cutDegree
    cutUpper upperSpace embed poly polyDegree hilbert big Y faithful pull incl read unit compat hz rays
  have idx (n : ℕ) : (N n).index = Fintype.card (Γ₀ ⧸ N n) := by
    change Nat.card (Γ₀ ⧸ N n) = _
    exact Nat.card_eq_fintype_card
  have norm (j h : ℕ) : ((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * (h : ℝ) =
      (h : ℝ) / (j : ℝ) := by simp [curve, div_eq_mul_inv, mul_comm]
  have half : ENNReal.ofReal (a / 2) < ENNReal.ofReal a :=
    (ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith)
  refine ⟨a / 2, half_pos ha, ?_⟩
  intro φ hφ
  constructor
  · have h := half.le.trans (sub φ hφ)
    simp only [norm] at h
    simp only [idx]
    exact h
  · obtain ⟨M, hM⟩ := eventually_atTop.1 (tail _ half)
    have sel (n : ℕ) : ∃ j : ℕ, n < j ∧ (M ≤ φ n →
        a / 2 * ((N (φ n)).index : ℝ) * (j : ℝ) <
          finrank ℂ (Y (φ n) j).regular) := by
      by_cases h : M ≤ φ n
      · obtain ⟨j, hj, hp, high⟩ := hM (φ n) h (n + 1)
        refine ⟨j, hj, fun _ => ?_⟩
        rw [norm] at high
        rw [idx]
        have hd : 0 < (Fintype.card (Γ₀ ⧸ N (φ n)) : ℝ) := by positivity
        apply (lt_div_iff₀ (show 0 < (j : ℝ) by positivity)).mp
        apply (lt_div_iff₀ hd).mp
        exact lt_of_not_ge fun bad => high.not_ge (ENNReal.ofReal_le_ofReal bad)
      · exact ⟨n+1, Nat.lt_succ_self _, fun hn => (h hn).elim⟩
    choose j hj using sel
    refine ⟨j, tendsto_atTop.2 ?_, ?_⟩
    · intro R₀
      filter_upwards [eventually_ge_atTop R₀] with n hn
      exact hn.trans (hj n).1.le
    · filter_upwards [hφ.eventually (eventually_ge_atTop M)] with n hn
      exact (hj n).2 hn
#print axioms volume_normal_curve_diagonal
end Q473Plus.Cad
